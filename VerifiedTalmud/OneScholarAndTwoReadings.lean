import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:3. Rabbi Avin is named at 30b:2. The objection needs both an accepted example and an interpretation placing it in the disputed class. Model the reed comparison as one continuous event. Reclassifying the example removes the objection without withdrawing acceptance. -/
namespace Talmud.OneScholarAndTwoReadings
open Catalog

def words : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בשחיטה", "העשויה", "כקולמוס"]

def context30bp2 : List String := ["מתיב", "רבי", "אבין", "שחט", "את", "הוושט", "למטה", "ואת", "הקנה", "למעלה", "או", "את", "הוושט", "למעלה", "ואת", "הקנה", "למטה", "שחיטתו", "כשרה", "אמאי", "והא", "ליכא", "שחיטה", "מפורעת"]
abbrev objection1996 (distinct accepted : Bool) := distinct && accepted
def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-unspecified» then decide ((context30bp2.drop 1).take 2 = ["רבי", "אבין"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «rabbi-avin-unspecified» = true ∧
     (words.drop 0).take 6 = ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה"]) ∧
    (objection1996 d a ≠ objection1996 false a ↔ d = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-avin-unspecified» = true ∧
     (words.drop 3).take 6 = ["והוא", "מפרק", "לה", "בשחיטה", "העשויה", "כקולמוס"]) ∧
    ((objection1996 true a && !objection1996 false a) = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OneScholarAndTwoReadings
