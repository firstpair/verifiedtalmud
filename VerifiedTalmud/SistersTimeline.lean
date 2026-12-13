import VerifiedTalmud.Catalog
/-! Sanhedrin 19b:4. SOURCE: two answers to the students. MODEL:
overlap requires both a valid first bond and a second marriage before the
first sister's death. No conclusion about exact dates or same-day cases. -/
namespace Talmud.SistersTimeline
open Catalog

def caseFor (speaker : Person) (valid : Bool) (death marriage : Nat) :=
  (speaker = «rabbi-yose-b-chalafta» ∧ death < marriage) ∨ (speaker = «rabbi-yehoshua-b-korha» ∧ valid = false)
def overlap (valid : Bool) (death marriage : Nat) := valid = true ∧ marriage < death

theorem excludes (p : Person) (v : Bool) (d m : Nat) (h : caseFor p v d m) :
    ¬overlap v d m := by
  rintro ⟨a,b⟩
  rcases h with ⟨_,e⟩|⟨_,e⟩
  · omega
  · simp_all

theorem dateAnswer (v : Bool) (d m : Nat) : caseFor «rabbi-yose-b-chalafta» v d m ↔ d < m := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-yehoshua-b-korha» := by decide
  simp [caseFor,h]

theorem validityAnswer (v : Bool) (d m : Nat) : caseFor «rabbi-yehoshua-b-korha» v d m ↔ v = false := by
  have h : «rabbi-yehoshua-b-korha» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [caseFor,h]

theorem independent : (caseFor «rabbi-yose-b-chalafta» true 1 2 ∧ ¬caseFor «rabbi-yehoshua-b-korha» true 1 2) ∧
    (caseFor «rabbi-yehoshua-b-korha» false 2 1 ∧ ¬caseFor «rabbi-yose-b-chalafta» false 2 1) := by
  simp [dateAnswer,validityAnswer]

end Talmud.SistersTimeline
