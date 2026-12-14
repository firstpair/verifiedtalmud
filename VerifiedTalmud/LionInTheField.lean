import VerifiedTalmud.Catalog
/-! 12a:14. A true flag means the owner has stationed a deterrent in the field. The lion is the image used in the objection of Rav Adda bar Mattana. Compare fields only by the presence of the deterrent. -/
namespace Talmud.LionInTheField
open Catalog

def words : List String := ["א\"ל", "רב", "אדא", "בר", "מתנה", "לאביי", "וכי", "מותר", "לאדם", "להרביץ", "ארי", "בתוך", "שדהו", "כדי", "שיראו", "עניים", "ויברחו"]

abbrev canGlean (lion : Bool) := !lion

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 2).take 3 = ["אדא", "בר", "מתנה"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["וכי", "מותר", "לאדם", "להרביץ", "ארי", "בתוך", "שדהו"]) ∧
    (canGlean l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["כדי", "שיראו", "עניים", "ויברחו"]) ∧
    (canGlean a = canGlean b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LionInTheField
