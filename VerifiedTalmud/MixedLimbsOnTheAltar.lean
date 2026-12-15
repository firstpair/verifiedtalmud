import VerifiedTalmud.Catalog
/-! 48a:12–14. The first flag marks Rabbi Eliezer’s view, the second a mixture. He places all on the altar, seeing the sin-offering flesh as wood; the Sages let the form decay and burn them. Kind 0 is a sin-offering, 1 a burnt offering. We say “rise and sin with a sin-offering to merit a sin-offering”, but not to merit a burnt offering. -/
namespace Talmud.MixedLimbsOnTheAltar
open Catalog

def paragraph12 : List String := ["והתנן", "אברי", "חטאת", "שנתערבו", "באברי", "עולה", "ר'", "אליעזר", "אומר", "יתנו", "למעלה", "ורואה", "אני", "את", "בשר", "חטאת", "למעלה", "כאילו", "היא", "עצים", "וחכמים", "אומרים", "תעובר", "צורתן", "ויצאו", "לבית", "השריפה"]
def paragraph13 : List String := ["אמאי", "לימא", "עמוד", "וחטא", "בשביל", "שתזכה"]
def paragraph14 : List String := ["עמוד", "וחטא", "בחטאת", "בשביל", "שתזכה", "בחטאת", "אמרינן", "עמוד", "וחטא", "בחטאת", "בשביל", "שתזכה", "בעולה", "לא", "אמרינן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev placeAll (eliezerView mixed : Bool) : Bool := eliezerView || !mixed
abbrev riseAndSin (sinKind gainKind : Nat) : Bool := sinKind == gainKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 2 = ["יתנו", "למעלה"]) ∧
    (placeAll true true = true ∧ placeAll false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 40).take 8 = ["עמוד", "וחטא", "בחטאת", "בשביל", "שתזכה", "בעולה", "לא", "אמרינן"]) ∧
    (riseAndSin 0 0 = true ∧ riseAndSin 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedLimbsOnTheAltar
