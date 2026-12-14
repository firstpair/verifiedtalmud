import VerifiedTalmud.Catalog
/-! 28b:13–14. The second flag marks the relative named in a ruling. The first marks the proposal that the ruling also covers the other relative. Under the proposed reading both relatives are covered, which leaves the Mishnah matching neither tanna. -/
namespace Talmud.StepsonOrBrotherInLaw
open Catalog

def paragraph13 : List String := ["חורגו", "לבדו:", "ת\"ר", "חורגו", "לבדו", "רבי", "יוסי", "אומר", "גיסו", "ותניא", "אידך", "גיסו", "לבדו", "ר'", "יהודה", "אומר", "חורגו"]
def paragraph14 : List String := ["מאי", "קאמר", "אילימא", "הכי", "קאמר", "חורגו", "לבדו", "והוא", "הדין", "לגיסו", "ואתא", "ר'", "יוסי", "למימר", "גיסו", "לבדו", "והוא", "הדין", "לחורגו", "אלא", "מתני'", "דקתני", "גיסו", "הוא", "ובנו", "וחתנו", "מני", "לא", "ר'", "יהודה", "ולא", "ר'", "יוסי"]

def words : List String := paragraph13 ++ paragraph14
abbrev alone (extended isNamed : Bool) := extended || isNamed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 4 = ["רבי", "יוסי", "אומר", "גיסו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 4 = ["ר'", "יהודה", "אומר", "חורגו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["חורגו", "לבדו", "רבי", "יוסי", "אומר", "גיסו"]) ∧
    (alone false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 3 = ["והוא", "הדין", "לגיסו"]) ∧
    (alone true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StepsonOrBrotherInLaw
