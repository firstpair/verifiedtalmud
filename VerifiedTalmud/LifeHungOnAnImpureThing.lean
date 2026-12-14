import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:20. The first flag marks that he desired an impure thing, the second that the water came from an impure jawbone. Measure for measure. Without the desire, the jawbone would not have been the measure. -/
namespace Talmud.LifeHungOnAnImpureThing
open Catalog

def words : List String := ["(שופטים", "טו,", "יט)", "ויבקע", "אלהים", "את", "המכתש", "אשר", "בלחי", "א\"ר", "יצחק", "דבי", "רבי", "אמי", "הוא", "איוה", "לדבר", "טמא", "לפיכך", "נתלו", "חייו", "בדבר", "טמא"]

abbrev hungOn (desiredImpure jawbone : Bool) := desiredImpure && jawbone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-the-school-of-rabbi-ami» then decide ((words.drop 10).take 4 = ["יצחק", "דבי", "רבי", "אמי"]) else
  false

theorem textualCase (d j : Bool) :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     (words.drop 14).take 4 = ["הוא", "איוה", "לדבר", "טמא"]) ∧
    (hungOn d j = true ↔ (d = true ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     (words.drop 18).take 5 = ["לפיכך", "נתלו", "חייו", "בדבר", "טמא"]) ∧
    (hungOn true true = true ∧ hungOn false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.LifeHungOnAnImpureThing
