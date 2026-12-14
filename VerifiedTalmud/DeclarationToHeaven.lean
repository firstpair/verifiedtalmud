import VerifiedTalmud.Catalog
/-! 29b:8–9. The first flag marks a declaration to the Temple and the second an actual delivery. A declaration to Heaven counts like delivery to a person. The first flag marks saplings that were redeemed and the second Bar Padda’s view, discussed before Rabbi Yirmeya as he dozed. -/
namespace Talmud.DeclarationToHeaven
open Catalog

def paragraph8 : List String := ["אפילו", "למאן", "דאמר", "התם", "חוזרת", "הכא", "שאני", "דאמירתו", "לגבוה", "כמסירתו", "להדיוט"]
def paragraph9 : List String := ["יתיב", "רבי", "אבין", "ורב", "יצחק", "ברבי", "קמיה", "דרבי", "ירמיה", "וקא", "מנמנם", "רבי", "ירמיה", "יתבי", "וקאמרי", "לבר", "פדא", "דאמר", "פדאן", "חוזרות", "וקודשות"]

def words : List String := paragraph8 ++ paragraph9
abbrev binding (toHeaven delivered : Bool) := toHeaven || delivered
abbrev sacredAgain (redeemed barPaddaView : Bool) := !redeemed || barPaddaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 19).take 1 = ["ירמיה"]) else
  if p = «bar-padda» then decide ((words.drop 26).take 2 = ["לבר", "פדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 7).take 4 = ["דאמירתו", "לגבוה", "כמסירתו", "להדיוט"]) ∧
    (binding true d = true ∧ (binding false d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 29).take 3 = ["פדאן", "חוזרות", "וקודשות"]) ∧
    (sacredAgain true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DeclarationToHeaven
