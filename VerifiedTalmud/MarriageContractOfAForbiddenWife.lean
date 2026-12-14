import VerifiedTalmud.Catalog
/-! 85a:15–16. The flags mark that the marriage disqualifies him and that it disqualifies her. A secondary relative remains fit for priesthood, so she has no marriage contract. Because he is disqualified and she is disqualified. -/
namespace Talmud.MarriageContractOfAForbiddenWife
open Catalog

def paragraph15 : List String := ["ת\"ר", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "יש", "לה", "כתובה", "פירות", "מזונות", "בלאות", "והיא", "פסולה", "וולדה", "פסול", "וכופין", "אותו", "להוציא", "שניות", "מדברי", "סופרים", "אין", "לה", "כתובה", "לא", "פירות", "לא", "מזונות", "ולא", "בלאות", "והיא", "כשירה", "וולדה", "כשר", "וכופין", "אותו", "להוציא"]
def paragraph16 : List String := ["אמר", "ר\"ש", "בן", "אלעזר", "מפני", "מה", "אמרו", "אלמנה", "לכ\"ג", "יש", "לה", "כתובה", "מפני", "שהוא", "פסול", "והיא", "פסולה", "וכ\"מ", "שהוא", "פסול", "והיא", "פסולה"]

def words : List String := paragraph15 ++ paragraph16
abbrev hasKetuba (heDisqualified sheDisqualified : Bool) : Bool := heDisqualified && sheDisqualified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 40).take 4 = ["אמר", "ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 21).take 6 = ["שניות", "מדברי", "סופרים", "אין", "לה", "כתובה"]) ∧
    (hasKetuba h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 52).take 5 = ["מפני", "שהוא", "פסול", "והיא", "פסולה"]) ∧
    (hasKetuba true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarriageContractOfAForbiddenWife
