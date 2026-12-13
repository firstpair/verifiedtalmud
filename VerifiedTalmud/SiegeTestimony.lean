import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:9:1–2. A husband's own testimony does not suffice. Distinguish
the named reporters of the Ashkelon precedent from its unnamed witnesses.
MODELING: sufficient evidence is an abstract predicate. No minimum witness
count, proof of an event or extension to ordinary criminal proceedings.
-/

namespace Talmud.SiegeTestimony
open Catalog

def supported (husband : Person) (testifies : Person → Prop) :=
  ∃ w, w ≠ husband ∧ testifies w

theorem removeOwnClaim (s : Person → Prop) :
    supported «rabbi-zechariah-b-hakatzav» (fun w =>
      w = «rabbi-zechariah-b-hakatzav» ∨ s w) ↔
    supported «rabbi-zechariah-b-hakatzav» s := by
  unfold supported
  constructor
  · rintro ⟨w,ne,hw⟩
    exact ⟨w,ne,hw.resolve_left ne⟩
  · rintro ⟨w,ne,hw⟩
    exact ⟨w,ne,Or.inr hw⟩

theorem independentSource (s t : Person → Prop) :
    supported «rabbi-zechariah-b-hakatzav» (fun w => s w ∨ t w) ↔
      supported «rabbi-zechariah-b-hakatzav» s ∨
      supported «rabbi-zechariah-b-hakatzav» t := by
  unfold supported
  constructor
  · rintro ⟨w,ne,hs|ht⟩
    · exact Or.inl ⟨w,ne,hs⟩
    · exact Or.inr ⟨w,ne,ht⟩
  · rintro (⟨w,ne,hs⟩|⟨w,ne,ht⟩)
    · exact ⟨w,ne,Or.inl hs⟩
    · exact ⟨w,ne,Or.inr ht⟩

def precedent (a b : Person) (permit : Prop → Prop) :=
  a = «rabbi-yose-hakohen» ∧ b = «rabbi-zechariah-b-hakatzav» ∧ permit True

def special (teacher : Person) (pledged evidence : Prop) :=
  teacher = «rabbi-elazar-b-pedat» ∧ (pledged → evidence)

theorem positiveCaseUnderdetermined (decision : Prop) :
    ∃ rule, precedent «rabbi-yose-hakohen» «rabbi-zechariah-b-hakatzav» rule ∧
      (rule False ↔ decision) := by
  exact ⟨fun e => e ∨ decision, ⟨rfl,rfl,Or.inl trivial⟩,by simp⟩

theorem cannotUseFinancialGroundAlone :
    ¬∃ f : Prop → Prop, ∀ pledge evidence,
      (special «rabbi-elazar-b-pedat» pledge evidence ↔ f True) := by
  rintro ⟨f,h⟩
  have yes := h False False
  have no := h True False
  simp [special] at yes no
  exact no yes

end Talmud.SiegeTestimony
