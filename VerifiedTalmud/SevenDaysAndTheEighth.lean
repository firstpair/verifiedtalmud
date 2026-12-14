import VerifiedTalmud.Catalog
/-! 31b:11–12. The mother is impure seven days after a boy; on the eighth all, parents included, can rejoice. Seven days, so that she will be as dear to her husband as at her wedding. ר"מ is taken as Rabbi Meir. -/
namespace Talmud.SevenDaysAndTheEighth
open Catalog

def paragraph11 : List String := ["ומפני", "מה", "אמרה", "תורה", "מילה", "לשמונה", "שלא", "יהו", "כולם", "שמחים", "ואביו", "ואמו", "עצבים"]
def paragraph12 : List String := ["תניא", "היה", "ר\"מ", "אומר", "מפני", "מה", "אמרה", "תורה", "נדה", "לשבעה", "מפני", "שרגיל", "בה", "וקץ", "בה", "אמרה", "תורה", "תהא", "טמאה", "שבעה", "ימים", "כדי", "שתהא", "חביבה", "על", "בעלה", "כשעת", "כניסתה", "לחופה"]

def words : List String := paragraph11 ++ paragraph12
abbrev niddahDays : Nat := 7
abbrev circumcisionDay : Nat := 8

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 2 = ["מילה", "לשמונה"]) ∧
    (c = circumcisionDay → c = niddahDays + 1) := by
  refine ⟨by decide, ?_⟩
  unfold circumcisionDay niddahDays
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 4 = ["תהא", "טמאה", "שבעה", "ימים"]) ∧
    (d = niddahDays → d = 7) := by
  refine ⟨by decide, ?_⟩
  unfold niddahDays
  omega

end Talmud.SevenDaysAndTheEighth
