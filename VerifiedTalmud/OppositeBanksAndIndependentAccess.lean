import VerifiedTalmud.Catalog
/-! 6b:1–2. Fix the forbidden object and the offer in either example. Independent access means the recipient could take it unaided. Evaluate only the cited stumbling-block inference and leave other grounds of prohibition open. -/
namespace Talmud.OppositeBanksAndIndependentAccess
open Catalog

def paragraph1 : List String := ["מנין", "שלא", "יושיט", "אדם", "כוס", "של", "יין", "לנזיר", "ואבר", "מן", "החי", "לבני", "נח", "ת\"ל", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול", "והא", "הכא", "דכי", "לא", "יהבינן", "ליה", "שקלי", "איהו", "וקעבר", "משום", "לפני", "עור", "לא", "תתן", "מכשול"]
def paragraph2 : List String := ["הב\"ע", "דקאי", "בתרי", "עברי", "נהרא", "דיקא", "נמי", "דקתני", "לא", "יושיט", "ולא", "קתני", "לא", "יתן", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev stumbling (barred offered independent : Bool) := barred && offered && !independent
abbrev mereGift (barred offered : Bool) := barred && offered

theorem textualCase (i : Bool) :
    ((words.drop 4).take 9 = ["כוס", "של", "יין", "לנזיר", "ואבר", "מן", "החי", "לבני", "נח"] ∧
     (words.drop 37).take 5 = ["הב\"ע", "דקאי", "בתרי", "עברי", "נהרא"]) ∧
    (stumbling true true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (b o i : Bool) :
    ((words.drop 45).take 6 = ["לא", "יושיט", "ולא", "קתני", "לא", "יתן"]) ∧
    (mereGift b o ≠ stumbling b o i ↔ b = true ∧ o = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> cases i <;> decide

end Talmud.OppositeBanksAndIndependentAccess
