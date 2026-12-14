import VerifiedTalmud.Catalog
/-! 46a:4–6. The first flag marks something planted by people and the second the view of Rabbi Yose bar Yehuda, to whom Rav Sheshet attributes the baraita. The first flag marks a tree planted for worship and the second his view. For him even a tree planted and later worshipped is forbidden; for the Rabbis only one planted for it. -/
namespace Talmud.TreePlantedThenWorshipped
open Catalog

def paragraph4 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "העכו\"ם", "העובדים", "את", "ההרים", "ואת", "הגבעות", "הן", "מותרין", "ועובדיהן", "בסייף", "ואת", "הזרעים", "ואת", "הירקות", "הן", "אסורין", "ועובדיהן", "בסייף"]
def paragraph5 : List String := ["א\"ל", "דאמר", "לך", "מני", "רבי", "יוסי", "בר", "יהודה", "היא", "דאמר", "אילן", "שנטעו", "ולבסוף", "עבדו", "אסור"]
def paragraph6 : List String := ["ולוקמה", "באילן", "שנטעו", "מתחלה", "לכך", "ורבנן", "לא", "ס\"ד", "דקתני", "דומיא", "דהר", "מה", "הר", "שלא", "נטעו", "מתחלה", "לכך", "אף", "האי", "נמי", "שלא", "נטעו", "מתחלה", "לכך"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev treeForbidden (plantedForIt yoseBYehuda : Bool) := plantedForIt || yoseBYehuda
abbrev itemForbidden (humanPlanted yoseBYehuda : Bool) := humanPlanted && yoseBYehuda

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["דרב", "ששת"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 27).take 4 = ["רבי", "יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 6 = ["את", "ההרים", "ואת", "הגבעות", "הן", "מותרין"]) ∧
    (itemForbidden false y = false ∧ itemForbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 33).take 5 = ["אילן", "שנטעו", "ולבסוף", "עבדו", "אסור"]) ∧
    (treeForbidden false y = y ∧ treeForbidden true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TreePlantedThenWorshipped
