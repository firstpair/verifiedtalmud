import VerifiedTalmud.Catalog
/-! 168a:11–12. First reading: one Sage holds that the court coerces, the other that it does not. The flags mark coercion and a real harm to the party who keeps a joint document. Rabban Shimon ben Gamliel is cited only by an abbreviation here and is left unnamed. All agree that the court coerces; Rabban Shimon ben Gamliel exempts the party only because sharing the document harms him (“you are like a lion to me”). -/
namespace Talmud.CoercionAgainstSodomiteConduct
open Catalog

def paragraph11 : List String := ["דמר", "סבר", "כופין", "ומר", "סבר", "אין", "כופין"]
def paragraph12 : List String := ["לא", "דכולי", "עלמא", "כופין", "והכא", "היינו", "טעמא", "דר\"ש", "בן", "גמליאל", "דאמר", "ליה", "לא", "ניחא", "לי", "דתהוי", "זכותך", "גבי", "זכותי", "דדמית", "עלאי", "כי", "אריא", "ארבא:"]

def words : List String := paragraph11 ++ paragraph12
abbrev mustJoin (courtCoerces harmedBySharedDocument : Bool) : Bool := courtCoerces && !harmedBySharedDocument

theorem textualCase (h : Bool) :
    ((words.drop 0).take 7 = ["דמר", "סבר", "כופין", "ומר", "סבר", "אין", "כופין"]) ∧
    (mustJoin false h = false ∧ mustJoin true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c h : Bool) :
    ((words.drop 7).take 4 = ["לא", "דכולי", "עלמא", "כופין"]) ∧
    (mustJoin true h = !h ∧ (mustJoin c h = true ↔ c = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.CoercionAgainstSodomiteConduct
