import VerifiedTalmud.Catalog
/-! 92a:10–12. Compare edible animal, internal animal and bird sin offerings for the garment washing rule. Test the full stated comparison with animal status fixed. Both northern slaughter and collection in a vessel enter the comparison. -/
namespace Talmud.TheRestrictionOnSinOfferingBlood
open Catalog

def paragraph10 : List String := ["ואימא", "בנאכלות", "הכתוב", "מדבר", "כדכתיב", "במקום", "קדוש", "תאכל", "אבל", "פנימיות", "לא", "רבי", "רחמנא", "תורת"]
def paragraph11 : List String := ["אי", "הכי", "אפילו", "חטאת", "העוף", "נמי", "מיעט", "רחמנא", "זאת"]
def paragraph12 : List String := ["ומה", "ראית", "מסתברא", "דחטאת", "[בהמה]", "פנימיות", "ה\"ל", "לרבויי", "שכן", "בהמה", "שחיטת", "צפון", "וקבלת", "כלי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev wash (eaten inner bird : Bool) := (eaten || inner) && !bird
abbrev parallels (animal north vessel : Bool) := animal && north && vessel

theorem textualCase  :
    ((words.drop 11).take 3 = ["רבי", "רחמנא", "תורת"] ∧
     (words.drop 20).take 3 = ["מיעט", "רחמנא", "זאת"]) ∧
    (wash true false false = true ∧ wash false true false = true ∧ wash true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n v : Bool) :
    ((words.drop 31).take 6 = ["שכן", "בהמה", "שחיטת", "צפון", "וקבלת", "כלי"]) ∧
    (parallels true n v = true ↔ n = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases v <;> decide

end Talmud.TheRestrictionOnSinOfferingBlood
