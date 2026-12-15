import VerifiedTalmud.Catalog
/-! 61a:2–3. The flags are Rabbi Shimon ben Elazar’s view, a city with Jewish residents, and a watchman. In a mixed city it is permitted; in a wholly gentile city only with a watchman. All gentile domains are one, so even in a mixed city the wine needs a watchman. -/
namespace Talmud.WatchmanForPurifiedGentileWine
open Catalog

def paragraph2 : List String := ["מתני׳", "המטהר", "יינו", "של", "עובד", "כוכבים", "ונותנו", "ברשותו", "(ו)בבית", "הפתוח", "לרשות", "הרבים", "בעיר", "שיש", "בה", "עובדי", "כוכבים", "וישראלים", "מותר", "בעיר", "שכולה", "עובדי", "כוכבים", "אסור", "עד", "שישב", "ומשמר"]
def paragraph3 : List String := ["ואין", "השומר", "צריך", "להיות", "יושב", "ומשמר", "אע\"פ", "שהוא", "יוצא", "ונכנס", "מותר", "ר\"ש", "בן", "אלעזר", "אומר", "רשות", "עובדי", "כוכבים", "אחת", "היא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev winePermitted (simeonView mixedCity watched : Bool) : Bool := watched || (mixedCity && !simeonView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 39).take 3 = ["בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 19).take 8 = ["בעיר", "שכולה", "עובדי", "כוכבים", "אסור", "עד", "שישב", "ומשמר"]) ∧
    (winePermitted false true w = true ∧ winePermitted false false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 42).take 4 = ["רשות", "עובדי", "כוכבים", "אחת"]) ∧
    (winePermitted true m w = w) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

end Talmud.WatchmanForPurifiedGentileWine
