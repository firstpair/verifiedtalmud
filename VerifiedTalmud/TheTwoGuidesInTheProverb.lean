import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AProtectiveMissionAlongTheWay
/-! 92b:17. Read the proverb as an inversion in treatment over time. Direct guidance is the higher distinction in the reply. Join the unfinished introduction with Bava Kamma 93a:1. Contrast the earlier direct guidance with the later mission of an angel, while retaining the purpose of protection. -/
namespace Talmud.TheTwoGuidesInTheProverb
open Catalog

def words : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "כד", "הוינן", "זוטרי", "לגברי", "השתא", "דקשישנא", "לדרדקי", "אמר", "ליה", "מעיקרא", "כתיב", "(שמות", "יג,", "כא)", "וה'", "הולך", "לפניהם", "יומם", "בעמוד", "ענן", "לנחותם", "הדרך", "ולילה", "בעמוד", "אש", "להאיר", "להם", "ולבסוף", "כתיב"]

abbrev late1326 := Talmud.AProtectiveMissionAlongTheWay.mission75
abbrev reversal1326 (earlyDirect lateDirect : Bool) := earlyDirect = true ∧ lateDirect = false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 10).take 7 = ["כד", "הוינן", "זוטרי", "לגברי", "השתא", "דקשישנא", "לדרדקי"]) ∧
    (reversal1326 true false ∧ ¬ reversal1326 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 24).take 6 = ["וה'", "הולך", "לפניהם", "יומם", "בעמוד", "ענן"] ∧
     (words.drop 37).take 2 = ["ולבסוף", "כתיב"]) ∧
    (late1326 = ["הנה", "אנכי", "שולח", "מלאך", "לפניך", "לשמרך", "בדרך"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoGuidesInTheProverb
