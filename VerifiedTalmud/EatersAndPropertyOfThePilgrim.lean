import VerifiedTalmud.Catalog
/-! 8b:4–5. The flags mark many eaters in his household and much property. With many eaters and little property he brings many peace-offerings, which feed his household, and few burnt-offerings. The minimum amounts apply when both his eaters and his property are few; when both are many, he gives “as he is able”. -/
namespace Talmud.EatersAndPropertyOfThePilgrim
open Catalog

def paragraph4 : List String := ["מתני׳", "מי", "שיש", "לו", "אוכלים", "מרובים", "ונכסים", "מועטים", "מביא", "שלמים", "מרובים", "ועולות", "מועטות", "נכסים", "מרובים", "ואוכלין", "מועטין", "מביא", "עולות", "מרובות", "ושלמים", "מועטין"]
def paragraph5 : List String := ["זה", "וזה", "מועט", "על", "זה", "נאמר", "מעה", "כסף", "שתי", "כסף", "זה", "וזה", "מרובים", "על", "זה", "נאמר", "(דברים", "טז,", "יז)", "איש", "כמתנת", "ידו", "כברכת", "ה'", "אלהיך", "אשר", "נתן", "לך:"]

def words : List String := paragraph4 ++ paragraph5
abbrev morePeace (eatersMany propertyMany : Bool) := eatersMany && !propertyMany
abbrev minimumApplies (eatersMany propertyMany : Bool) := !eatersMany && !propertyMany

theorem textualCase (e p : Bool) :
    ((words.drop 8).take 5 = ["מביא", "שלמים", "מרובים", "ועולות", "מועטות"]) ∧
    (morePeace e true = false ∧ morePeace true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (e p : Bool) :
    ((words.drop 22).take 8 = ["זה", "וזה", "מועט", "על", "זה", "נאמר", "מעה", "כסף"]) ∧
    (minimumApplies e p = true ↔ e = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.EatersAndPropertyOfThePilgrim
