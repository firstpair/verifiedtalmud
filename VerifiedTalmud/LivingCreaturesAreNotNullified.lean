import VerifiedTalmud.Catalog
/-! 73a:7–8. The first flag marks an item in a known place, the second a living creature. A litra pressed somewhere in a circle of figs has no defined place and is nullified. The flags are as before. Living creatures are significant and are never nullified. -/
namespace Talmud.LivingCreaturesAreNotNullified
open Catalog

def paragraph7 : List String := ["דרסה", "בעיגול", "ואינו", "יודע", "באיזה", "מקום", "בעיגול", "דרסה", "או", "לצפונה", "או", "לדרומה", "דברי", "הכל", "יעלו"]
def paragraph8 : List String := ["רב", "אשי", "אמר", "אפי'", "תימא", "רבנן", "בעלי", "חיים", "חשיבי", "ולא", "בטלי"]

def words : List String := paragraph7 ++ paragraph8
abbrev nullified (definedPlace living : Bool) : Bool := !definedPlace && !living

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 6 = ["ואינו", "יודע", "באיזה", "מקום", "בעיגול", "דרסה"]) ∧
    (nullified false l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 21).take 5 = ["בעלי", "חיים", "חשיבי", "ולא", "בטלי"]) ∧
    (nullified d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LivingCreaturesAreNotNullified
