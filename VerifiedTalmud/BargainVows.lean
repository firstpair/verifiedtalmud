import VerifiedTalmud.Catalog

namespace Talmud.BargainVows
open Catalog

/- SOURCE: Jerusalem Nedarim 3:1:1,3.
MODELING: Separate the prices spoken from the negotiating intention.
For Zeira’s qualification leave the mixed case open, then test
the suggested extension of invalidity from one side to the other. -/

def overlap (ask bid : Nat) := ∃ price, ask ≤ price ∧ price ≤ bid

theorem literalFailure (mid delta : Nat) (h : 0 < delta) :
    ¬ overlap (mid + delta) (mid - delta) := by
  rintro ⟨price,hp⟩
  omega

def relaxation (ask bid d : Nat) := overlap (ask-d) (bid+d)

theorem reciprocalConcession (ask bid d : Nat) :
    relaxation ask bid d ↔ ask ≤ bid + 2*d := by
  constructor
  · rintro ⟨_,hp⟩
    omega
  · intro h
    exact ⟨bid+d,by omega⟩

def release (sage : Person) (insistA insistB needs : Prop) :=
  sage = «rav-zera» ∧ ((insistA ∧ insistB) → needs) ∧
    ((¬ insistA ∧ ¬ insistB) → ¬ needs)

theorem underdetermined (a b : Prop) :
    (∀ n, release «rav-zera» a b n) ↔ (a ↔ ¬ b) := by
  constructor
  · intro h
    have := h False
    have := h True
    unfold release at *
    grind
  · unfold release
    grind

theorem extension (a b n : Prop) :
    (release «rav-zera» a b n ∧ ((¬ a ∨ ¬ b) → ¬ n)) ↔ (n ↔ a ∧ b) := by
  unfold release
  grind

def unconditional (r : Person) (need : Prop) :=
  (r = «rabbi-elazar-b-pedat» ∧ ¬ need) ∨
  ((r = rav ∨ r = «shmuel-(amora)») ∧ need)

theorem consistency (a b : Prop) :
    (∃ n, unconditional rav n ∧ unconditional «shmuel-(amora)» n ∧
      release «rav-zera» a b n) ↔ a ∨ b := by
  simp [unconditional,release,rav,«shmuel-(amora)»,«rabbi-elazar-b-pedat»]
  constructor
  · rintro ⟨n,hn,_,h⟩
    grind
  · intro h
    exact ⟨True,trivial,fun _ _ => trivial,by grind⟩

theorem bothReadings (a b : Prop) :
    ((∃ n, unconditional «rabbi-elazar-b-pedat» n ∧ release «rav-zera» a b n) ∧
      (∃ n, unconditional rav n ∧ unconditional «shmuel-(amora)» n ∧
        release «rav-zera» a b n)) ↔ (a ↔ ¬ b) := by
  rw [consistency]
  constructor
  · rintro ⟨⟨n,h,k⟩,d⟩
    simp [unconditional,«rabbi-elazar-b-pedat»,rav,«shmuel-(amora)»] at h
    unfold release at k
    grind
  · intro e
    exact ⟨⟨False,.inl ⟨rfl,id⟩,(underdetermined a b).mpr e False⟩,by grind⟩

end Talmud.BargainVows
