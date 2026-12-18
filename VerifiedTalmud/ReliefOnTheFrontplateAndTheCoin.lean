import VerifiedTalmud.Catalog
/-! 20a:13–14. Given the raised appearance of the frontplate, the objection also requires that only the background was worked. The coin has a worked background. The frontplate has directly formed letters. Compare the objection for a common relief setting. -/
namespace Talmud.ReliefOnTheFrontplateAndTheCoin
open Catalog

def paragraph13 : List String := ["ותוכות", "לא", "ורמינהו", "לא", "היה", "כתבו", "שוקע", "אלא", "בולט", "כדינרי", "זהב", "והא", "דינרי", "זהב", "תוכות", "הן"]
def paragraph14 : List String := ["כדינרי", "זהב", "ולא", "כדינרי", "זהב", "כדינרי", "זהב", "דבולט", "ולא", "כדינרי", "זהב", "דאילו", "התם", "תוכות", "הכא", "יריכות"]

def words : List String := paragraph13 ++ paragraph14
abbrev conflict2052 (raised direct : Bool) := raised && !direct

theorem textualCase (d : Bool) :
    ((words.drop 3).take 8 = ["לא", "היה", "כתבו", "שוקע", "אלא", "בולט", "כדינרי", "זהב"] ∧
     (words.drop 11).take 5 = ["והא", "דינרי", "זהב", "תוכות", "הן"]) ∧
    (conflict2052 true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    ((words.drop 21).take 11 = ["כדינרי", "זהב", "דבולט", "ולא", "כדינרי", "זהב", "דאילו", "התם", "תוכות", "הכא", "יריכות"]) ∧
    (conflict2052 r false ≠ conflict2052 r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReliefOnTheFrontplateAndTheCoin
