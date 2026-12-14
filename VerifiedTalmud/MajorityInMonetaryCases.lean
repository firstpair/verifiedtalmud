import VerifiedTalmud.Catalog
/-! 3b:12–13. Count the judges on each side: two against one decides. The first flag marks that the majority rules in capital cases, the second that monetary cases are more lenient. By an a fortiori inference the majority then rules in monetary cases. -/
namespace Talmud.MajorityInMonetaryCases
open Catalog

def paragraph12 : List String := ["אבל", "בדיני", "ממונות", "לא", "אלא", "הא", "דתנן", "שנים", "אומרים", "זכאי", "ואחד", "אומר", "חייב", "זכאי", "שנים", "אומרים", "חייב", "ואחד", "אומר", "זכאי", "חייב", "נימא", "דלא", "כרבי", "יאשיה"]
def paragraph13 : List String := ["אפילו", "תימא", "רבי", "יאשיה", "מייתי", "לה", "בקל", "וחומר", "מדיני", "נפשות", "ומה", "דיני", "נפשות", "דחמירי", "אמר", "רחמנא", "זיל", "בתר", "רובא", "דיני", "ממונות", "לא", "כל", "שכן:"]

def words : List String := paragraph12 ++ paragraph13
abbrev exempt (forExempt forLiable : Nat) : Bool := forLiable < forExempt
abbrev monetaryFollows (capitalFollows lenient : Bool) := capitalFollows && lenient

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 22).take 3 = ["דלא", "כרבי", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 7).take 7 = ["שנים", "אומרים", "זכאי", "ואחד", "אומר", "חייב", "זכאי"]) ∧
    (exempt 2 1 = true ∧ exempt 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 35).take 9 = ["ומה", "דיני", "נפשות", "דחמירי", "אמר", "רחמנא", "זיל", "בתר", "רובא"]) ∧
    (monetaryFollows true true = true ∧ monetaryFollows false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MajorityInMonetaryCases
