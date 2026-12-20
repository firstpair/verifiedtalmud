import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheDaughterOfRavAshiInGittin
/-! 69a:13. Contrast collection from Mar with collection from Rav Sama’s orphan son. Record intermediate quality first and the oath second. Both features change with the source of collection. Compare the three source words in the two accounts. A matching relationship supplies a search key. It does not settle the identity of the two unnamed women. -/
namespace Talmud.TheDaughterOfRavAshiInKetubot
open Catalog

def words : List String := ["מאי", "תא", "שמע", "דרבינא", "אגביה", "לברתיה", "דרב", "אשי", "ממר", "בריה", "דרב", "אשי", "בינונית", "ושלא", "בשבועה", "מבריה", "דרב", "סמא", "בריה", "דרב", "אשי", "זבורית", "בשבועה"]


def collection (orphan : Bool) := (!orphan,orphan)
def designation := (words.drop 5).take 3

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["דרבינא"]) else
  if p = «daughter-of-rav-ashi» then decide ((words.drop 5).take 3 = ["לברתיה", "דרב", "אשי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 8).take 4 = ["ממר", "בריה", "דרב", "אשי"]) else
  if p = «rav-sama-b-rav-ashi» then decide ((words.drop 16).take 5 = ["דרב", "סמא", "בריה", "דרב", "אשי"]) else
  false

theorem whichLand (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «daughter-of-rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 3).take 20 = ["דרבינא", "אגביה", "לברתיה", "דרב", "אשי", "ממר", "בריה", "דרב", "אשי", "בינונית", "ושלא", "בשבועה", "מבריה", "דרב", "סמא", "בריה", "דרב", "אשי", "זבורית", "בשבועה"]) ∧
    ((collection o).1 ≠ (collection o).2 ∧ (collection o).1 ≠ (collection (!o)).1 ∧ (collection o).2 ≠ (collection (!o)).2) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem sharedDescription :
    (inPassage «daughter-of-rav-ashi» = true ∧
     (words.drop 5).take 3 = ["לברתיה", "דרב", "אשי"]) ∧
    (designation = TheDaughterOfRavAshiInGittin.designation ∧ designation.length = 3 ∧ words ≠ TheDaughterOfRavAshiInGittin.words) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDaughterOfRavAshiInKetubot
