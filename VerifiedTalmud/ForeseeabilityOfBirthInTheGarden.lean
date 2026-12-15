import VerifiedTalmud.Catalog
/-! 58a:8–10. Fix negligent entry. The strict view imposes liability even if the eventual damage is accidental. Leave open whether visible proximity to birth makes the whole sequence negligent. -/
namespace Talmud.ForeseeabilityOfBirthInTheGarden
open Catalog

def paragraph8 : List String := ["ירדה", "כדרכה", "והזיקה", "משלמת", "מה", "שהזיקה:", "בעי", "רבי", "ירמיה", "ירדה", "כדרכה", "והזיקה", "במי", "לידה", "מהו"]
def paragraph9 : List String := ["אליבא", "דמאן", "דאמר", "תחלתו", "בפשיעה", "וסופו", "באונס", "חייב", "לא", "תיבעי", "לך", "כי", "תיבעי", "לך", "אליבא", "דמאן", "דאמר", "תחלתו", "בפשיעה", "וסופו", "באונס", "פטור", "מאי"]
def paragraph10 : List String := ["מי", "אמרינן", "כיון", "דתחלתו", "בפשיעה", "וסופו", "באונס", "פטור", "או", "דלמא", "הכא", "כולה", "בפשיעה", "הוא", "דכיון", "דקא", "חזי", "דקריבה", "לה", "למילד", "איבעי", "ליה", "לנטורה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liable (mixedLiable whollyNegligent : Bool) := mixedLiable || whollyNegligent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 9 = ["בעי", "רבי", "ירמיה", "ירדה", "כדרכה", "והזיקה", "במי", "לידה", "מהו"] ∧
     (words.drop 18).take 8 = ["תחלתו", "בפשיעה", "וסופו", "באונס", "חייב", "לא", "תיבעי", "לך"]) ∧
    (liable true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 46).take 15 = ["או", "דלמא", "הכא", "כולה", "בפשיעה", "הוא", "דכיון", "דקא", "חזי", "דקריבה", "לה", "למילד", "איבעי", "ליה", "לנטורה"]) ∧
    (liable false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ForeseeabilityOfBirthInTheGarden
