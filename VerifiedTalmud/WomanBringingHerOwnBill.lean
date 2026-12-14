import VerifiedTalmud.Catalog
/-! 23b:12–14. View 1 is Rav Yosef’s, view 2 Abaye’s. The flag marks the Land of Israel, where her own declaration is not needed. He reverses the distinction: abroad, where the husband’s challenge is ignored, she is credible. -/
namespace Talmud.WomanBringingHerOwnBill
open Catalog

def paragraph12 : List String := ["גמ׳", "והתניא", "כשם", "שאין", "נאמנות", "לומר", "מת", "בעלה", "כך", "אין", "נאמנות", "להביא", "גיטה", "אמר", "רב", "יוסף", "לא", "קשיא", "כאן", "בארץ", "כאן", "בחו\"ל"]
def paragraph13 : List String := ["בארץ", "דלאו", "אדיבורה", "דידה", "קא", "סמכינן", "מהימנא", "בחו\"ל", "דאדיבורה", "דידה", "קא", "סמכינן", "לא", "מהימנא"]
def paragraph14 : List String := ["א\"ל", "אביי", "אדרבה", "איפכא", "מסתברא", "בארץ", "דאי", "אתי", "בעל", "מערער", "משגחינן", "ביה", "דאיכא", "למימר", "לקלקולא", "קא", "מיכוונה", "לא", "מהימנא", "בחוצה", "לארץ", "דאי", "אתי", "בעל", "מערער", "לא", "משגחינן", "ביה", "מהימנא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev credibleWithOwnBill (view : Nat) (inTheLand : Bool) := if view = 1 then inTheLand else !inTheLand

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 37).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 7 = ["אמר", "רב", "יוסף", "לא", "קשיא", "כאן", "בארץ"]) ∧
    (credibleWithOwnBill 1 true = true ∧ credibleWithOwnBill 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 3 = ["אדרבה", "איפכא", "מסתברא"]) ∧
    (credibleWithOwnBill 2 true = false ∧ credibleWithOwnBill 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanBringingHerOwnBill
