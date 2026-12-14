import VerifiedTalmud.Catalog
/-! 103b:1–3. The first flag says another priest removes it, the second that he does so with his teeth. Only a fellow priest with his teeth may remove it; not with an instrument and not the priest himself. The first flag says preparations for a mitzva override Shabbat, as Rabbi Eliezer holds, the second that the act can be done differently. Even when the preparation overrides Shabbat, one changes the manner as far as possible. The abbreviation ר"א is left unnamed as ambiguous, though the view fits Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.WartRemovedWithTheTeeth
open Catalog

def paragraph1 : List String := ["מאי", "היא", "דתניא", "כהן", "שעלתה", "בו", "יבלת", "חבירו", "חותכה", "לו", "בשיניו", "בשיניו", "אין", "בכלי", "לא", "חבירו", "אין", "איהו", "לא"]
def paragraph2 : List String := ["מני", "אילימא", "רבנן", "ובמקדש", "כיון", "דאמרי", "רבנן", "בעלמא", "משום", "שבות", "הכא", "מה", "לי", "הוא", "מה", "לי", "חבירו"]
def paragraph3 : List String := ["אלא", "לאו", "ר\"א", "דאמר", "בעלמא", "חייב", "חטאת", "והכא", "אע\"ג", "דמכשירי", "מצוה", "דוחין", "את", "השבת", "כמה", "דאפשר", "לשנויי", "משנינן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev permitted (byFriend withTeeth : Bool) : Bool := byFriend && withTeeth
abbrev mustVary (preparationOverrides canVary : Bool) : Bool := preparationOverrides && canVary

theorem textualCase (f t : Bool) :
    ((words.drop 7).take 4 = ["חבירו", "חותכה", "לו", "בשיניו"]) ∧
    (permitted f t = true ↔ f = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (c : Bool) :
    ((words.drop 50).take 4 = ["כמה", "דאפשר", "לשנויי", "משנינן"]) ∧
    (mustVary true c = c ∧ mustVary false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WartRemovedWithTheTeeth
