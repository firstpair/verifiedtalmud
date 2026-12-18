import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FlockProof
open Catalog
set_option autoImplicit false

/-! SOURCE test flock size only. Keep schools collective. -/
def middle (p : Person) (n : Nat) := p = «rabbi-yose-b-chalafta» ∧ 4 ≤ n

def cite0 : List String := ["בכורה", "חדא", "מי", "לא", "מיחייבא", "ולטעמיך", "מתנות", "חדא", "מי", "לא", "מיחייבא", "אלא", "אמר", "רב", "אשי", "עשויות", "שמעשות", "את", "בעליהן", "ואומרות", "לו", "קום", "עשה", "מצוה"]
def cite1 : List String := ["תניא", "דבי", "רבי", "ישמעאל", "בר'", "יוסי", "אומר", "משום", "אביו", "ארבע", "שנאמר", "(שמות", "כא,", "לז)", "וארבע", "צאן", "תחת", "השה"]
def cite2 : List String := ["תניא", "אמר", "רבי", "אלמלא", "דבריהן", "דברי", "תורה", "ודברי", "בריבי", "קבלה", "אנן", "דברי", "בריבי", "שומעין", "וכל", "שכן", "שדבריהם", "דברי", "קבלה", "ודברי", "בריבי", "דברי", "תורה"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((cite0.drop 11).take 4 = ["אלא", "אמר", "רב", "אשי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((cite1.drop 1).take 5 = ["דבי", "רבי", "ישמעאל", "בר'", "יוסי"]) else
  if p = «rabi» then decide ((cite2.drop 1).take 3 = ["אמר", "רבי", "אלמלא"]) else
  false

private theorem lower_difference_core (n : Nat) :
    (2 ≤ n ∧ ¬middle «rabbi-yose-b-chalafta» n) ↔ n = 2 ∨ n = 3 := by
  simp [middle]
  omega

theorem lower_difference (n : Nat) :
    (participant «rav-ashi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabi» = true) ∧
    ((2 ≤ n ∧ ¬middle «rabbi-yose-b-chalafta» n) ↔ n = 2 ∨ n = 3) := by
  refine ⟨by decide, ?_⟩
  simp [middle]
  omega

private theorem upper_difference_core (n : Nat) :
    (middle «rabbi-yose-b-chalafta» n ∧ n < 5) ↔ n = 4 := by
  simp [middle]
  omega

theorem upper_difference (n : Nat) :
    (participant «rav-ashi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabi» = true) ∧
    ((middle «rabbi-yose-b-chalafta» n ∧ n < 5) ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [middle]
  omega

private theorem test_pair_core (a b : Nat) :
    ((2 ≤ a ∧ ¬middle «rabbi-yose-b-chalafta» a) ∧
      (middle «rabbi-yose-b-chalafta» b ∧ b < 5)) ↔
      (a = 2 ∨ a = 3) ∧ b = 4 := by
  rw [lower_difference_core,upper_difference_core]

theorem test_pair (a b : Nat) :
    (participant «rav-ashi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabi» = true) ∧
    (((2 ≤ a ∧ ¬middle «rabbi-yose-b-chalafta» a) ∧
      (middle «rabbi-yose-b-chalafta» b ∧ b < 5)) ↔
      (a = 2 ∨ a = 3) ∧ b = 4) := by
  refine ⟨by decide, ?_⟩
  rw [lower_difference_core,upper_difference_core]

end Talmud.FlockProof
