import VerifiedTalmud.Catalog
/-! 153a:17. If both a deaf-mute and a minor travel with him, to whom does he give his pouch? The flags mark their presence; the dilemma arises only when both are there. According to Rabbi Eliezer (rabbi-eliezer-b-hyrcanus, spelled out as ר' אליעזר) a deaf-mute has more halakhic intelligence than a minor, as the baraita about a deaf-mute’s teruma shows. Rabbi Yitzḥak, the tradent, is left unnamed (the Tanna is not settled). The flag marks a deaf-mute. -/
namespace Talmud.DeafMuteAndMinorWithThePouch
open Catalog

def words : List String := ["איבעיא", "להו", "חרש", "וקטן", "מאי", "אליבא", "דר\"א", "לא", "תיבעי", "לך", "דתניא", "ר'", "יצחק", "אומר", "משום", "ר'", "אליעזר", "תרומת", "חרש"]

abbrev dilemma (deaf minor : Bool) : Bool := deaf && minor
abbrev aboveMinor (p : Person) (deaf : Bool) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus») && deaf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["איבעיא", "להו", "חרש", "וקטן", "מאי"]) ∧
    (dilemma true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 8 = ["ר'", "יצחק", "אומר", "משום", "ר'", "אליעזר", "תרומת", "חרש"]) ∧
    (aboveMinor «rabbi-eliezer-b-hyrcanus» d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeafMuteAndMinorWithThePouch
