import VerifiedTalmud.Catalog
/-! 10a:13. In the dispute with bar Padda, take the first ruling to give effect to explicit fetal consecration. A model accepting only that first route differs from the two-route account precisely for consecration via the mother. Conversely, allowing consecration of everything included in a pregnant animal can leave explicit designation of the unborn alone ineffective. Use the first version of the argument. -/
namespace Talmud.TwoWaysOfConsecratingTheUnborn
open Catalog

def words : List String := ["וצריכא", "דאי", "אשמעינן", "בהך", "קמייתא", "התם", "הוא", "דאקדשיה"]
def context10ap12 : List String := ["גמ׳", "אתמר", "בר", "פדא", "אמר", "אין", "קדושה", "חלה", "על", "עוברין", "ורבי", "יוחנן", "אמר", "קדושה", "חלה", "על", "עוברין", "ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "רבי", "יוחנן", "הקדיש", "חטאת", "מעוברת", "וילדה", "רצה", "בה", "מתכפר", "רצה", "בוולדה", "מתכפר"]
def context10bp1 : List String := ["לעוברה", "גופיה", "אבל", "הכא", "דאקדשיה", "לאימיה", "הא", "בכלל", "אימיה", "לא", "קדוש"]
def context10bp2 : List String := ["ואי", "אשמעינן", "בתרייתא", "התם", "הוא", "דאקדיש", "לה", "וכל", "דאית", "בה", "אבל", "הכא", "דאקדשיה", "ליה", "כיון", "דליתיה", "אבראי", "לא", "קדיש", "צריכא"]


def covered (direct throughDam target : Bool) := if target then direct else throughDam

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((context10ap12.drop 2).take 2 = ["בר", "פדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10ap12.drop 10).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem firstAlone (x : Bool) :
    (inPassage «bar-padda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10bp1.drop 0).take 2 = ["לעוברה", "גופיה"] ∧
     (words.drop 1).take 4 = ["דאי", "אשמעינן", "בהך", "קמייתא"]) ∧
    (covered true false x ≠ covered true true x ↔ x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem secondAlone (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10bp1.drop 0).take 2 = ["לעוברה", "גופיה"] ∧
     (context10bp2.drop 5).take 5 = ["דאקדיש", "לה", "וכל", "דאית", "בה"] ∧
     (words.drop 5).take 3 = ["התם", "הוא", "דאקדשיה"]) ∧
    (covered false true x ≠ covered true true x ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TwoWaysOfConsecratingTheUnborn
