import VerifiedTalmud.Catalog
/-! 65a:6–7. The number counts the birds. One might have thought at least two, from “of doves or of pigeons”; “and he shall bring it” teaches that even one bird is valid. The flags mark the result of the a fortiori (a sheep needs the north but no priest, so a bird should need no priest) and the verse. The inference would not require a priest; the verse does. -/
namespace Talmud.EvenOneBirdAndAPriestToPinch
open Catalog

def paragraph6 : List String := ["לפי", "שנאמר", "(ויקרא", "א,", "יד)", "והקריב", "מן", "התורים", "או", "מן", "בני", "היונה", "יכול", "המתנדב", "עוף", "לא", "יפחות", "משני", "פרידין", "ת\"ל", "והקריבו", "אפילו", "פרידה", "אחת", "יביא", "אל", "המזבח"]
def paragraph7 : List String := ["מה", "ת\"ל", "(ויקרא", "א,", "טו)", "הכהן", "לקבוע", "לו", "כהן", "שיכול", "והלא", "דין", "הוא", "ומה", "בן", "צאן", "שקבע", "לו", "צפון", "לא", "קבע", "לו", "כהן", "עוף", "שלא", "קבע", "לו", "צפון", "אינו", "דין", "שלא", "יקבע", "לו", "כהן", "ת\"ל", "אל", "הכהן", "לקבוע", "לו", "כהן"]

def words : List String := paragraph6 ++ paragraph7
abbrev validDonation (birds : Nat) : Bool := decide (1 ≤ birds)
abbrev priestRequired (inference verse : Bool) := verse || inference

theorem textualCase (n : Nat) :
    ((words.drop 19).take 6 = ["ת\"ל", "והקריבו", "אפילו", "פרידה", "אחת", "יביא"]) ∧
    (validDonation (n + 1) = true ∧ validDonation 0 = false) := by
  refine ⟨by decide, ?_⟩
  simp [validDonation]

theorem consequence (i : Bool) :
    ((words.drop 61).take 6 = ["ת\"ל", "אל", "הכהן", "לקבוע", "לו", "כהן"]) ∧
    (priestRequired false true = true ∧ priestRequired false false = false ∧ priestRequired i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.EvenOneBirdAndAPriestToPinch
