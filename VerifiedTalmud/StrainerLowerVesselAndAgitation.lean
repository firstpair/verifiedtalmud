import VerifiedTalmud.Catalog
/-! 115b:10–11. Keep the upper vessel exposed and assume no agitation. Model the historical classification alone. Compare stirred and unstirred cases under the restriction reported by Simon in the name of Yehoshua ben Levi. -/
namespace Talmud.StrainerLowerVesselAndAgitation
open Catalog

def paragraph10 : List String := ["דעבר", "לה", "במסננת", "כר'", "נחמיה", "דתניא", "מסננת", "יש", "בה", "משום", "גילוי", "אמר", "רבי", "נחמיה", "אימתי", "בזמן", "שהתחתונה", "מגולה", "אבל", "בזמן", "שהתחתונה", "מכוסה", "אף", "על", "פי", "שהעליונה", "מגולה", "אין", "בה", "משום", "גילוי", "לפי", "שארס", "של", "נחש", "דומה", "לספוג", "וצף", "ועומד", "במקומו"]
def paragraph11 : List String := ["לאו", "איתמר", "עלה", "א\"ר", "סימון", "אריב\"ל", "לא", "שנו", "אלא", "שלא", "טרקו", "אבל", "טרקו", "אסור"]

def words : List String := paragraph10 ++ paragraph11
abbrev exceptionApplies (lowerCovered stirred : Bool) := lowerCovered && !stirred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 12).take 2 = ["רבי", "נחמיה"]) else
  if p = «rabbi-simon» then decide ((words.drop 44).take 1 = ["סימון"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 45).take 1 = ["אריב\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 7 = ["אמר", "רבי", "נחמיה", "אימתי", "בזמן", "שהתחתונה", "מגולה"] ∧
     (words.drop 18).take 13 = ["אבל", "בזמן", "שהתחתונה", "מכוסה", "אף", "על", "פי", "שהעליונה", "מגולה", "אין", "בה", "משום", "גילוי"]) ∧
    (exceptionApplies c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 43).take 11 = ["א\"ר", "סימון", "אריב\"ל", "לא", "שנו", "אלא", "שלא", "טרקו", "אבל", "טרקו", "אסור"]) ∧
    (exceptionApplies c true ≠ exceptionApplies c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StrainerLowerVesselAndAgitation
