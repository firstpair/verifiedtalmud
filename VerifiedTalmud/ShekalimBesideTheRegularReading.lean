import VerifiedTalmud.Catalog
/-! 29b:18–19. Number successive portions consecutively. Count immediate neighbors in either direction, excluding coincidence. Assume seasonal availability as stated. Test adjacency only, without inferring exclusivity among proposed readings. -/
namespace Talmud.ShekalimBesideTheRegularReading
open Catalog

def paragraph18 : List String := ["מיתיבי", "חל", "להיות", "בפרשה", "הסמוכה", "לה", "בין", "מלפניה", "ובין", "מלאחריה", "קורין", "אותה", "וכופלין", "אותה"]
def paragraph19 : List String := ["בשלמא", "למ\"ד", "כי", "תשא", "היינו", "דמתרמי", "בההוא", "זימנא"]

def words : List String := paragraph18 ++ paragraph19
abbrev neighbor (regular special : Nat) := regular + 1 = special ∨ special + 1 = regular
abbrev compatibleSchedule (possible : Bool) (regular special : Nat) := possible = true ∧ neighbor regular special

theorem textualCase (a b : Nat) :
    ((words.drop 3).take 11 = ["בפרשה", "הסמוכה", "לה", "בין", "מלפניה", "ובין", "מלאחריה", "קורין", "אותה", "וכופלין", "אותה"]) ∧
    (neighbor a b ↔ a ≠ b ∧ a ≤ b+1 ∧ b ≤ a+1) := by
  refine ⟨by decide, ?_⟩
  unfold neighbor
  omega

theorem consequence (a b : Nat) :
    ((words.drop 14).take 8 = ["בשלמא", "למ\"ד", "כי", "תשא", "היינו", "דמתרמי", "בההוא", "זימנא"]) ∧
    (compatibleSchedule true a b ↔ compatibleSchedule true b a) := by
  refine ⟨by decide, ?_⟩
  simp [compatibleSchedule, neighbor, or_comm]

end Talmud.ShekalimBesideTheRegularReading
