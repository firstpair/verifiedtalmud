import VerifiedTalmud.Catalog
/-! 58a:12–14. Metal vessels generally receive impurity, whereas the two seals in this case do not. The proposed contrast therefore holds. The cited rule excludes even vessels of earth from susceptibility under both Torah and rabbinic law. The required contrast fails whatever one assumes about the seal. -/
namespace Talmud.WhichMaterialExplainsTheSealException
open Catalog

def paragraph12 : List String := ["ה\"נ", "מסתברא", "מדקתני", "זה", "וזה", "אין", "מקבלין", "טומאה", "אי", "אמרת", "בשלמא", "של", "מתכת", "הני", "הוא", "דלא", "מקבלי", "טומאה", "הא", "כלים", "דידהו", "מקבלי", "טומאה"]
def paragraph13 : List String := ["אלא", "אי", "אמרת", "בשל", "טיט", "תנן", "הני", "הוא", "דלא", "מקבלי", "טומאה", "הא", "כלים", "דידהו", "מקבלי", "טומאה"]
def paragraph14 : List String := ["והא", "תניא", "כלי", "אבנים", "כלי", "גללים", "וכלי", "אדמה", "אין", "מקבלין", "טומאה", "לא", "מדברי", "תורה", "ולא", "מדברי", "סופרים", "אלא", "ש\"מ", "של", "מתכת", "ש\"מ:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev contrast121 (sealItem vessel : Bool) := !sealItem && vessel

theorem textualCase  :
    ((words.drop 8).take 5 = ["אי", "אמרת", "בשלמא", "של", "מתכת"] ∧
     (words.drop 18).take 5 = ["הא", "כלים", "דידהו", "מקבלי", "טומאה"]) ∧
    (contrast121 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 23).take 6 = ["אלא", "אי", "אמרת", "בשל", "טיט", "תנן"] ∧
     (words.drop 41).take 9 = ["כלי", "אבנים", "כלי", "גללים", "וכלי", "אדמה", "אין", "מקבלין", "טומאה"] ∧
     (words.drop 56).take 5 = ["אלא", "ש\"מ", "של", "מתכת", "ש\"מ:"]) ∧
    (contrast121 s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhichMaterialExplainsTheSealException
