import VerifiedTalmud.Catalog
/-! 100b:10–12. Use two alternative endpoints, end of day and burial. The all-day test alone applies on the interval from an early burial until the end of the day. The following objection questions applying this analysis to the day of death. For the two candidate cutoffs to agree at the earlier endpoint they must coincide. Any strict difference is already visible there, regardless of which endpoint comes first. -/
namespace Talmud.RabbiAndTheBurialCutoff
open Catalog

def paragraph10 : List String := ["ומאי", "תנאי", "דתניא", "עד", "מתי", "מתאונן", "עליו", "כל", "היום", "רבי", "אומר", "כל", "זמן", "שלא", "נקבר"]
def paragraph11 : List String := ["במאי", "עסקינן", "אילימא", "ביום", "מיתה", "מי", "איכא", "דלית", "ליה", "דיום", "מיתה", "דתפיס", "לילו", "מדרבנן"]
def paragraph12 : List String := ["ותו", "רבי", "אומר", "כל", "זמן", "שלא", "נקבר", "הא", "קברו", "אישתרי", "ליה", "ומי", "איכא", "דלית", "ליה", "(עמוס", "ח,", "י)", "ואחריתה", "כיום", "מר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def untilTime (t cut : Nat) := t < cut

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (t evening burial : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 8 = ["כל", "היום", "רבי", "אומר", "כל", "זמן", "שלא", "נקבר"] ∧
     (words.drop 36).take 4 = ["הא", "קברו", "אישתרי", "ליה"]) ∧
    ((untilTime t evening ∧ ¬ untilTime t burial) ↔ burial ≤ t ∧ t < evening) := by
  refine ⟨by decide, ?_⟩
  unfold untilTime
  omega

theorem consequence (b e : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 2 = ["ביום", "מיתה"] ∧
     (words.drop 11).take 4 = ["כל", "זמן", "שלא", "נקבר"] ∧
     (words.drop 47).take 3 = ["ואחריתה", "כיום", "מר"]) ∧
    ((untilTime (min b e) b ↔ untilTime (min b e) e) ↔ b = e) := by
  refine ⟨by decide, ?_⟩
  unfold untilTime
  omega

end Talmud.RabbiAndTheBurialCutoff
