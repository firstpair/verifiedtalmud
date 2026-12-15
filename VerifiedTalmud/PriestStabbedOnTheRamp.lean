import VerifiedTalmud.Catalog
/-! 23a:11–12. The first flag marks that one reached within four cubits of the other first, the second that the other took a knife and stabbed him. Both happened in the incident. Two: the city or the Temple courtyards. The speaker, Rabbi Tzadok, is left unnamed because the catalog has two identical entries for him. -/
namespace Talmud.PriestStabbedOnTheRamp
open Catalog

def paragraph11 : List String := ["מעשה", "שהיו", "שניהן", "שוין", "ורצין", "ועולין", "בכבש", "ת\"ר", "מעשה", "בשני", "כהנים", "שהיו", "שניהן", "שוין", "ורצין", "ועולין", "בכבש", "קדם", "אחד", "מהן", "לתוך", "ארבע", "אמות", "של", "חבירו", "נטל", "סכין", "ותקע", "לו", "בלבו"]
def paragraph12 : List String := ["עמד", "רבי", "צדוק", "על", "מעלות", "האולם", "ואמר", "אחינו", "בית", "ישראל", "שמעו", "הרי", "הוא", "אומר", "(דברים", "כא,", "א)", "כי", "ימצא", "חלל", "באדמה", "ויצאו", "זקניך", "ושופטיך", "אנו", "על", "מי", "להביא", "עגלה", "ערופה", "על", "העיר", "או", "על", "העזרות", "געו", "כל", "העם", "בבכיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev bloodshed (reachedFourCubits stabbed : Bool) : Bool := reachedFourCubits && stabbed
abbrev places (n : Nat) : Bool := n == 2

theorem textualCase (r s : Bool) :
    ((words.drop 17).take 13 = ["קדם", "אחד", "מהן", "לתוך", "ארבע", "אמות", "של", "חבירו", "נטל", "סכין", "ותקע", "לו", "בלבו"]) ∧
    (bloodshed r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence  :
    ((words.drop 60).take 5 = ["על", "העיר", "או", "על", "העזרות"]) ∧
    (places 2 = true ∧ places 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestStabbedOnTheRamp
