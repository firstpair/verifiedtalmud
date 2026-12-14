import VerifiedTalmud.Catalog
/-! 52a:12–13. The first flag says the candidate is a woman, a slave or a minor, the second that the orphans’ father appointed him. The court does not appoint such people, but the father may. Rabban Shimon ben Gamliel, who dissents on the final accounting in the same baraita, is taken to be Rabban Shimon ben Gamliel II. The flags are what the dream says and what the law says. Dreams neither raise nor lower, so the decision follows the law whatever the dream says. -/
namespace Talmud.StewardsAndDreams
open Catalog

def paragraph12 : List String := ["וצריך", "לחשב", "עמהן", "באחרונה", "ר\"ש", "בן", "גמליאל", "אומר", "אינו", "צריך", "אין", "עושין", "אפוטרופין", "נשים", "ועבדים", "וקטנים", "ואם", "מינן", "אבי", "יתומין", "הרשות", "בידו"]
def paragraph13 : List String := ["ההוא", "אפוטרופוס", "דהוה", "בשבבותיה", "דר'", "מאיר", "דהוה", "קא", "מזבין", "ארעתא", "וזבין", "עבדי", "ולא", "שבקיה", "ר'", "מאיר", "אחוו", "ליה", "בחלמיה", "אני", "להרוס", "ואתה", "לבנות", "אפילו", "הכי", "לא", "אשגח", "אמר", "דברי", "חלומות", "לא", "מעלין", "ולא", "מורידין"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayBeSteward (womanSlaveOrMinor fatherAppointed : Bool) := !womanSlaveOrMinor || fatherAppointed
abbrev decision (dreamsCount dream law : Bool) := if dreamsCount then dream else law

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 6 = ["ר\"ש", "בן", "גמליאל", "אומר", "אינו", "צריך"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 4 = ["ולא", "שבקיה", "ר'", "מאיר"]) else
  false

theorem textualCase (w f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 12 = ["אין", "עושין", "אפוטרופין", "נשים", "ועבדים", "וקטנים", "ואם", "מינן", "אבי", "יתומין", "הרשות", "בידו"]) ∧
    (mayBeSteward w f = false ↔ w = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 50).take 6 = ["דברי", "חלומות", "לא", "מעלין", "ולא", "מורידין"]) ∧
    (decision false d l = l ∧ decision false d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.StewardsAndDreams
