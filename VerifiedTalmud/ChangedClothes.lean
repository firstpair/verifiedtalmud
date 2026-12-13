import VerifiedTalmud.Catalog

namespace Talmud.ChangedClothes
open Catalog
set_option autoImplicit false

/-! Distinct possible failures of attention: insufficient care
for the actual garment, or loss of oversight in another's hand. -/
inductive Case where | shawl | garments
def subject : Case → Person
  | .shawl => «rabbi-yonatan-b-elazar»
  | .garments => «yonatan-b-amram»

def lapse (c : Case) (expected actual : Nat) (oversight : Prop) :=
  match c with
  | .shawl => ¬oversight
  | .garments => expected < actual

theorem extra_care (c : Case) (ordinary special : Nat) (h : ordinary < special) :
    lapse c ordinary special True ↔ subject c = «yonatan-b-amram» := by
  cases c <;> simp [lapse,subject,h] <;> decide

theorem custody (c : Case) (level : Nat) :
    lapse c level level False ↔ subject c = «rabbi-yonatan-b-elazar» := by
  cases c <;> simp [lapse,subject] <;> decide

theorem distinguish (e a : Nat) (o : Prop) :
    ¬(lapse .shawl e a o ↔ lapse .garments e a o) ↔ (o ↔ e < a) := by
  simp [lapse]
  <;> grind

theorem reversed (ordinary special : Nat) (h : ordinary < special) (o : Prop) :
    lapse .garments ordinary special o ∧ ¬lapse .garments special ordinary o := by
  simp [lapse,h]
  omega

/-- Compare the workers' prior purification alone with the added
answer about maintaining care against third-party contact. -/
inductive Explanation where | prior | combined
def voice : Explanation → Option Person
  | .prior => some «rabbi-yitzhak-nappaha»
  | .combined => none

def sufficient (e : Explanation) (clean vigilant : Prop) :=
  clean ∧ (e = .combined → vigilant)

theorem fails_to_separate (e : Explanation) (clean : Prop) (h : clean) :
    (sufficient e clean True ↔ sufficient e clean False) ↔
      voice e = some «rabbi-yitzhak-nappaha» := by
  cases e <;> simp [sufficient,voice,h]

theorem worker_test (c d v : Prop) :
    sufficient .combined c d ∧ ¬sufficient .combined c v ↔ c ∧ d ∧ ¬v := by
  simp [sufficient]
  grind

theorem reliance (clean returnPossible announced : Prop) :
    sufficient .combined clean returnPossible ∧
      ¬sufficient .combined clean (returnPossible ∧ ¬announced) ↔
    clean ∧ returnPossible ∧ announced := by
  rw [worker_test]
  grind

end Talmud.ChangedClothes
