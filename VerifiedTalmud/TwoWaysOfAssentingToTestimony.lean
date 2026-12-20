import VerifiedTalmud.Catalog
/-! 31b:11. Fix the denial and other prerequisites. For one who did not independently swear, assent must answer an administered oath. Use Rabbi Shimon’s criterion of continuing ability to give effective testimony. Assume the first denial removes that ability for the second and hold the wording identical. -/
namespace Talmud.TwoWaysOfAssentingToTestimony
open Catalog

def words : List String := ["מתני׳", "שבועת", "העדות", "כיצד", "אמר", "לשנים", "בואו", "והעידוני", "שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "או", "שאמרו", "לו", "אין", "אנו", "יודעין", "לך", "עדות", "משביע", "אני", "עליכם", "ואמרו", "אמן", "הרי", "אלו", "חייבין"]
def context31bp12 : List String := ["השביע", "עליהם", "חמש", "פעמים", "חוץ", "לב\"ד", "ובאו", "לב\"ד", "והודו", "פטורין", "כפרו", "חייבין", "על", "כל", "אחת", "ואחת", "השביע", "עליהן", "ה'", "פעמים", "בפני", "ב\"ד", "וכפרו", "אינן", "חייבין", "אלא", "אחת", "אר\"ש", "מה", "טעם", "הואיל", "ואינם", "יכולין", "לחזור", "ולהודות"]
def context31bp13 : List String := ["כפרו", "שניהן", "כאחד", "שניהן", "חייבין", "בזה", "אחר", "זה", "הראשון", "חייב", "והשני", "פטור", "כפר", "אחד", "והודה", "אחד", "הכופר", "חייב"]


def sworn (self requested amen : Bool) := self || (requested && amen)
def liveRefusal (swore couldStillTestify : Bool) := swore && couldStillTestify

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context31bp12.drop 27).take 3 = ["אר\"ש", "מה", "טעם"]) else
  false

theorem twoFormulations (r a : Bool) :
    ((words.drop 8).take 6 = ["שבועה", "שאין", "אנו", "יודעין", "לך", "עדות"] ∧
     (words.drop 22).take 8 = ["משביע", "אני", "עליכם", "ואמרו", "אמן", "הרי", "אלו", "חייבין"]) ∧
    (sworn false r a = true ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem abilityToTestify (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context31bp12.drop 30).take 5 = ["הואיל", "ואינם", "יכולין", "לחזור", "ולהודות"] ∧
     (context31bp13.drop 5).take 7 = ["בזה", "אחר", "זה", "הראשון", "חייב", "והשני", "פטור"] ∧
     (words.drop 4).take 4 = ["אמר", "לשנים", "בואו", "והעידוני"]) ∧
    (liveRefusal w true ≠ liveRefusal w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoWaysOfAssentingToTestimony
