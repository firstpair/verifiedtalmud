import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:5. Treat setting up a segmented lamp as putting its parts back together. Isolate the objection based on resemblance to building. Beit Hillel exclude building in utensils from this analysis. Other possible restrictions are outside the model. -/
namespace Talmud.TheJointedCandelabrum
open Catalog

def words : List String := ["ואין", "זוקפין", "את", "המנורה:", "מאי", "קא", "עביד", "אמר", "רב", "חיננא", "בר", "ביסנא", "הכא", "במנורה", "של", "חליות", "עסקינן", "דמחזי", "כבונה", "דב\"ש", "סברי", "יש", "בנין", "בכלים", "וב\"ה", "סברי", "אין", "בנין", "בכלים", "ואין", "סתירה", "בכלים"]

abbrev buildingObjection (shammai jointed : Bool) := shammai && jointed

def inPassage (p : Person) : Bool :=
  if p = «rav-hinnana-bar-bisna» then decide ((words.drop 8).take 4 = ["רב", "חיננא", "בר", "ביסנא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-hinnana-bar-bisna» = true ∧
     (words.drop 12).take 7 = ["הכא", "במנורה", "של", "חליות", "עסקינן", "דמחזי", "כבונה"] ∧
     (words.drop 19).take 5 = ["דב\"ש", "סברי", "יש", "בנין", "בכלים"]) ∧
    (buildingObjection true j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-hinnana-bar-bisna» = true ∧
     (words.drop 24).take 8 = ["וב\"ה", "סברי", "אין", "בנין", "בכלים", "ואין", "סתירה", "בכלים"]) ∧
    (buildingObjection true j ≠ buildingObjection false j ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TheJointedCandelabrum
