import VerifiedTalmud.Catalog
/-! 29a:14–15. Four matters cause the lights to be eclipsed and four cause property to be delivered to the kingdom: eight in all. The flags mark one who keeps paid documents and one who lends at interest. Either is among the causes listed. -/
namespace Talmud.FourCausesOfEclipseAndConfiscation
open Catalog

def paragraph14 : List String := ["ובשביל", "ארבעה", "דברים", "מאורות", "לוקין", "על", "כותבי", "(פלסתר)", "ועל", "מעידי", "עדות", "שקר", "ועל", "מגדלי", "בהמה", "דקה", "בא\"י", "ועל", "קוצצי", "אילנות", "טובות"]
def paragraph15 : List String := ["ובשביל", "ד'", "דברים", "נכסי", "בעלי", "בתים", "נמסרין", "למלכות", "על", "משהי", "שטרות", "פרועים", "ועל", "מלוי", "ברבית"]

def words : List String := paragraph14 ++ paragraph15
abbrev causesListed (eclipse confiscation : Nat) : Nat := eclipse + confiscation
abbrev deliveredToKingdom (keepsPaidDeeds lendsAtInterest : Bool) : Bool := keepsPaidDeeds || lendsAtInterest

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 5 = ["ובשביל", "ארבעה", "דברים", "מאורות", "לוקין"]) ∧
    (a = 4 → b = 4 → causesListed a b = 8) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

theorem consequence (k i : Bool) :
    ((words.drop 29).take 7 = ["על", "משהי", "שטרות", "פרועים", "ועל", "מלוי", "ברבית"]) ∧
    (deliveredToKingdom k i = true ↔ k = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases i <;> decide

end Talmud.FourCausesOfEclipseAndConfiscation
