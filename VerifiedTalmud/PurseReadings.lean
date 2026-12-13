import VerifiedTalmud.Catalog

namespace Talmud.PurseReadings
open Catalog

/- SOURCE: Jerusalem Shevuot 6:3:1–2.
MODELING: Both witnesses repeat the ordered pair "200 denarii,
found 50 sela" with opposite statuses. Preserve both rows and
test whether a rule on the two amounts can fit them. Keep Yaakov’s
separate early linguistic proposal distinct from the purse cases. -/

inductive Report where | eight | fifty | twoHundred | goldEight deriving DecidableEq
inductive Found where | goldEight | fifty | twoHundred deriving DecidableEq

def ordinary (r : Report) (f : Found) :=
  (r = .eight ∧ f = .goldEight) ∨ (r = .fifty ∧ f = .twoHundred) ∨
    (r = .twoHundred ∧ f = .fifty)

def tithe (r : Report) (f : Found) :=
  (r = .goldEight ∧ f = .fifty) ∨ (r = .twoHundred ∧ f = .fifty)

theorem soleCollision (r : Report) (f : Found) :
    ordinary r f ∧ tithe r f ↔ r = .twoHundred ∧ f = .fifty := by
  cases r <;> cases f <;> simp [ordinary,tithe]

theorem fit (keep : Report → Found → Prop) :
    (∃ status : Report → Found → Prop, ∀ r f, keep r f →
      (ordinary r f → ¬ status r f) ∧ (tithe r f → status r f)) ↔
      ¬ keep .twoHundred .fifty := by
  constructor
  · rintro ⟨_,h⟩ k
    obtain ⟨a,b⟩ := h _ _ k
    obtain ⟨c,d⟩ := (soleCollision _ _).mpr ⟨rfl,rfl⟩
    exact a c (b d)
  · intro h
    refine ⟨tithe,fun r f k => ⟨?_,id⟩⟩
    intro a b
    obtain ⟨rfl,rfl⟩ := (soleCollision r f).mp ⟨a,b⟩
    exact h k

theorem extraContext (a b : Prop) :
    (∃ status : Prop → Prop, ¬ status a ∧ status b) ↔ ¬ (a ↔ b) := by
  constructor
  · rintro ⟨f,n,h⟩ e
    exact n ((propext e).symm ▸ h)
  · exact fun k => ⟨fun x => x ↔ b,k,Iff.rfl⟩

inductive Wording where | singular | plural deriving DecidableEq

def detail (reporter : Person) (w : Wording) :=
  reporter = «rebbi-jacob-b-abinna» ∧ w = .singular

theorem numberCannotBeDropped :
    ¬ ∃ fixed : Prop, ∀ w, fixed ↔ detail «rebbi-jacob-b-abinna» w := by
  rintro ⟨_,h⟩
  have a := (h .singular).mpr ⟨rfl,rfl⟩
  have e := ((h .plural).mp a).2
  cases e

theorem preserveDetail {A : Type} (encode : Wording → A) :
    (∃ test : A → Prop, ∀ w, test (encode w) ↔ detail «rebbi-jacob-b-abinna» w) ↔
      encode .singular ≠ encode .plural := by
  constructor
  · rintro ⟨f,k⟩ e
    have a := (k .singular).mpr ⟨rfl,rfl⟩
    rw [e] at a
    have g := ((k .plural).mp a).2
    cases g
  · intro e
    refine ⟨fun a => encode .singular = a,?_⟩
    intro w
    cases w <;> simp [detail,e]

end Talmud.PurseReadings
