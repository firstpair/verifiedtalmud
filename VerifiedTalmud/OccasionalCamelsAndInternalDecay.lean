import VerifiedTalmud.Catalog
/-! 52b:4–7. Assume a cover sufficient only for oxen. The alternate version treats even occasional visits as foreseeable. Assume common camels. Leave unresolved whether negligence for one cause transfers to this other cause. -/
namespace Talmud.OccasionalCamelsAndInternalDecay
open Catalog

def paragraph4 : List String := ["אלא", "לאו", "דאתיין", "לפרקים", "ואתו", "גמלים", "וארעוהו", "ואתו", "שוורים", "ונפלו", "ביה", "וקתני", "חייב", "אלמא", "כיון", "דאתיין", "לפרקים", "פושע", "הוא", "דאיבעי", "ליה", "אסוקי", "אדעתיה"]
def paragraph5 : List String := ["לעולם", "כראוי", "לשוורים", "ולא", "כראוי", "לגמלים", "ושכיחי", "גמלים", "ודקא", "קשיא", "לך", "פושע", "הוא", "איידי", "דנסיב", "רישא", "כסהו", "כראוי", "נסיב", "סיפא", "נמי", "לא", "כסהו", "כראוי"]
def paragraph6 : List String := ["איכא", "דאמרי", "הא", "נמי", "ודאי", "לא", "איבעיא", "לן", "דכיון", "דאתיין", "לפרקים", "פושע", "הוא", "דאיבעי", "ליה", "אסוקי", "אדעתיה"]
def paragraph7 : List String := ["כי", "איבעי", "לן", "הכי", "הוא", "דאיבעיא", "לן", "כסהו", "כסוי", "שיכול", "לעמוד", "בפני", "שוורים", "ואינו", "יכול", "לעמוד", "בפני", "גמלים", "ושכיחי", "גמלים", "והתליע", "מתוכו", "מהו", "מי", "אמרינן", "מגו", "דהוי", "פושע", "אצל", "גמלים", "הוי", "פושע", "נמי", "לענין", "התלעה", "או", "דלמא", "לא", "אמרינן", "מגו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev negligent (regular occasional anticipates : Bool) := regular || (occasional && anticipates)
abbrev decayLiability (regular extendsRisk : Bool) := negligent regular false true && extendsRisk

theorem textualCase (a : Bool) :
    ((words.drop 2).take 5 = ["דאתיין", "לפרקים", "ואתו", "גמלים", "וארעוהו"] ∧
     (words.drop 29).take 2 = ["ושכיחי", "גמלים"] ∧
     (words.drop 55).take 5 = ["דכיון", "דאתיין", "לפרקים", "פושע", "הוא"]) ∧
    ((negligent true false a ≠ negligent false true a) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    ((words.drop 82).take 5 = ["ושכיחי", "גמלים", "והתליע", "מתוכו", "מהו"] ∧
     (words.drop 99).take 5 = ["או", "דלמא", "לא", "אמרינן", "מגו"]) ∧
    (decayLiability true t = t ∧ decayLiability true t ≠ decayLiability true (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OccasionalCamelsAndInternalDecay
