import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65b:4–5. The first flag marks wine that gives flavor to the food, the second flavor that improves it. Libation wine spoils dried figs, so the figs were permitted. Whatever benefits from the flavor is forbidden; whatever does not, such as vinegar on split beans, is permitted. -/
namespace Talmud.WineOnDriedFigsInTheShip
open Catalog

def paragraph4 : List String := ["מתני׳", "יין", "נסך", "שנפל", "ע\"ג", "ענבים", "ידיחן", "והן", "מותרות", "ואם", "היו", "מבוקעות", "אסורות", "נפל", "ע\"ג", "תאנים", "או", "על", "גבי", "תמרים", "אם", "יש", "בהן", "בנותן", "טעם", "אסור", "ומעשה", "בביתוס", "בן", "זונן", "שהביא", "גרוגרות", "בספינה", "ונשתברה", "חבית", "של", "יין", "נסך", "ונפל", "על", "גביהן", "ושאל", "לחכמים", "והתירום"]
def paragraph5 : List String := ["זה", "הכלל", "כל", "שבהנאתו", "בנותן", "טעם", "אסור", "כל", "שאין", "בהנאתו", "בנותן", "טעם", "מותר", "כגון", "חומץ", "שנפל", "ע\"ג", "גריסין:"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbiddenByFlavor (givesFlavor improves : Bool) := givesFlavor && improves

def inPassage (p : Person) : Bool :=
  if p = «boethus-b-zunen» then decide ((words.drop 27).take 3 = ["בביתוס", "בן", "זונן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «boethus-b-zunen» = true ∧
     (words.drop 26).take 7 = ["ומעשה", "בביתוס", "בן", "זונן", "שהביא", "גרוגרות", "בספינה"]) ∧
    (forbiddenByFlavor true false = false ∧ forbiddenByFlavor false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (g i : Bool) :
    (inPassage «boethus-b-zunen» = true ∧
     (words.drop 46).take 5 = ["כל", "שבהנאתו", "בנותן", "טעם", "אסור"]) ∧
    (forbiddenByFlavor g i = true ↔ (g = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

end Talmud.WineOnDriedFigsInTheShip
