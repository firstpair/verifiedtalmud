import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98a:5. The objection to Rav Kahana puts the frames above the loaded wagon. Under that reading no gap in this upper layer removes the covering underneath. Measure clear gaps in handbreadths. For Shmuel’s answer use a preloading stage with no lower beam roof. Assume the ordinary joining rule for gaps smaller than three. This gives the exact condition needed for the open space argument. -/
namespace Talmud.AFrameOnAnAlreadyCoveredWagon
open Catalog

def words : List String := ["א\"ר", "כהנא", "באטבעי", "אטבעי", "היכא", "מנח", "להו", "אגבא", "דעגלה", "עגלה", "גופא", "מקורה", "הואי"]

def context98ap5 : List String := ["א\"ר", "כהנא", "באטבעי", "אטבעי", "היכא", "מנח", "להו", "אגבא", "דעגלה", "עגלה", "גופא", "מקורה", "הואי"]
def context98bp1 : List String := ["אמר", "שמואל", "ביתדות"]
def context98ap4 : List String := ["סוף", "סוף", "סומכא", "דקרש", "כמה", "הוי", "אמתא", "כמה", "הוה", "מותיב", "ארבעה", "פשא", "לה", "אמתא", "כי", "שדי", "לה", "מר", "ביני", "וביני", "כלבוד", "דמי", "הניחא", "למ\"ד", "קרשים", "מלמטן", "עוביין", "אמה", "מלמעלן", "כלין", "והולכין", "עד", "כאצבע", "שפיר", "אלא", "למ\"ד", "כשם", "שמלמטן", "עוביין", "אמה", "כך", "מלמעלה", "עוביין", "אמה", "מאי", "איכא", "למימר"]
def openBelow (covered : Bool) (gap : Nat) := covered = false ∧ 3 ≤ gap
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context98ap5.drop 0).take 2 = ["א\"ר", "כהנא"]) else
  if p = «shmuel-(amora)» then decide ((context98bp1.drop 0).take 3 = ["אמר", "שמואל", "ביתדות"]) else
  false

theorem textualCase (gap : Nat) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 2).take 1 = ["באטבעי"] ∧
     (words.drop 3).take 6 = ["אטבעי", "היכא", "מנח", "להו", "אגבא", "דעגלה"] ∧
     (words.drop 9).take 4 = ["עגלה", "גופא", "מקורה", "הואי"]) ∧
    (((context98ap4.drop 14).take 8 = ["כי", "שדי", "לה", "מר", "ביני", "וביני", "כלבוד", "דמי"]) ∧ (¬ openBelow true gap)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [openBelow]

theorem consequence (g : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["עגלה", "גופא", "מקורה", "הואי"]) ∧
    (((context98ap4.drop 14).take 8 = ["כי", "שדי", "לה", "מר", "ביני", "וביני", "כלבוד", "דמי"]) ∧ ((openBelow false g ∧ ¬ openBelow true g) ↔ 3 ≤ g)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [openBelow]

end Talmud.AFrameOnAnAlreadyCoveredWagon
