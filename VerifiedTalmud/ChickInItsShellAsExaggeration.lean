import VerifiedTalmud.Catalog
/-! 4a:10–11. They disagree with Rabbi Eliezer ben Yaakov only once the chick has entered the world; before hatching all forbid it. The first flag marks hatching, the second the Rabbis’ view. Rabbi Eliezer ben Yaakov is not named because the catalog holds two entries for him. As hyperbole, since a shell is not food; the first flag marks hyperbole, so the literal reading fails whatever the shell. -/
namespace Talmud.ChickInItsShellAsExaggeration
open Catalog

def paragraph10 : List String := ["מאי", "קליפתו", "אילימא", "קליפה", "ממש", "קליפה", "בת", "אכילה", "היא", "אלא", "אפרוח", "בקליפתו", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "אליעזר", "בן", "יעקב", "אלא", "היכא", "דיצא", "לאויר", "העולם", "אבל", "היכא", "דלא", "יצא", "לאויר", "העולם", "לא", "פליגי"]
def paragraph11 : List String := ["אלא", "אפרוח", "וקליפתו", "גוזמא", "הכא", "נמי", "תאכל", "היא", "ואמה", "גוזמא"]

def words : List String := paragraph10 ++ paragraph11
abbrev chickPermitted (hatched rabbisView : Bool) := hatched && rabbisView
abbrev literalReading (isHyperbole edibleShell : Bool) := !isHyperbole && edibleShell

theorem textualCase (r : Bool) :
    ((words.drop 12).take 5 = ["עד", "כאן", "לא", "פליגי", "רבנן"]) ∧
    (chickPermitted false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    ((words.drop 35).take 4 = ["אלא", "אפרוח", "וקליפתו", "גוזמא"]) ∧
    (literalReading true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ChickInItsShellAsExaggeration
