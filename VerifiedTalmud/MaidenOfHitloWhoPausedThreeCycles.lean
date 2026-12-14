import VerifiedTalmud.Catalog
/-! 9b:7–8. The first flag marks bleeding at even intervals, the second intervals that decreased or increased. On this reading even intervals fix a pattern and her time suffices, and the baraita follows Rabbi Dosa. Plain Rabbi Dosa is the catalog entry rabbi-dosa. The young woman in Hitlo paused for three cycles and the Sages ruled her time sufficient; fewer than three cycles are not enough under the mishna’s rule. -/
namespace Talmud.MaidenOfHitloWhoPausedThreeCycles
open Catalog

def paragraph7 : List String := ["תני", "לא", "שפיחתה", "והותירה", "אלא", "אפי'", "כוונה", "ואיבעית", "אימא", "ה\"ק", "ולא", "שכוונה", "אלא", "שפיחתה", "והותירה", "אבל", "כוונה", "קבעה", "לה", "וסת", "ודיה", "שעתה", "ומני", "רבי", "דוסא", "היא"]
def paragraph8 : List String := ["ר\"א", "אומר", "כל", "אשה", "שעברו", "עליה", "וכו'", "תניא", "אמר", "להם", "רבי", "אליעזר", "לחכמים", "מעשה", "בריבה", "אחת", "בהיתלו", "שהפסיקה", "שלש", "עונות", "ובא", "מעשה", "לפני", "חכמים", "ואמרו", "דיה", "שעתה"]

def words : List String := paragraph7 ++ paragraph8
abbrev patternSuffices (evenIntervals irregular : Bool) := evenIntervals && !irregular
abbrev herTimeSuffices (missedCycles : Nat) : Bool := 3 ≤ missedCycles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 23).take 3 = ["רבי", "דוסא", "היא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 36).take 3 = ["רבי", "אליעזר", "לחכמים"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 7 = ["אבל", "כוונה", "קבעה", "לה", "וסת", "ודיה", "שעתה"]) ∧
    (patternSuffices true false = true ∧ patternSuffices true true = false ∧ patternSuffices false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 7 = ["מעשה", "בריבה", "אחת", "בהיתלו", "שהפסיקה", "שלש", "עונות"]) ∧
    (herTimeSuffices 3 = true ∧ herTimeSuffices 2 = false ∧ herTimeSuffices 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaidenOfHitloWhoPausedThreeCycles
