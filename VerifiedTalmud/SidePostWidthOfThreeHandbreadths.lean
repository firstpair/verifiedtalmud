import VerifiedTalmud.Catalog
/-! 14b:10–11. Ten handbreadths high and of any width for the first Tanna; Rabbi Yosei requires three handbreadths of width. Widths are counted in whole handbreadths. Rabbi Yosei of the mishna is Rabbi Yosei ben Ḥalafta. Rabbi Eliezer requires two side posts for an alleyway, the Rabbis one. The Gemara answers that the plural means side posts in general. ר"א is read as Rabbi Eliezer, as the English has it, since requiring two side posts is Rabbi Eliezer’s known view. -/
namespace Talmud.SidePostWidthOfThreeHandbreadths
open Catalog

def paragraph10 : List String := ["מתני׳", "לחיין", "שאמרו", "גובהן", "עשרה", "טפחים", "ורחבן", "ועוביין", "כל", "שהוא", "ר'", "יוסי", "אומר", "רחבן", "ג'", "טפחים:"]
def paragraph11 : List String := ["גמ׳", "לחיין", "שאמרו", "כו'", "לימא", "תנן", "סתמא", "כר\"א", "דאמר", "לחיין", "בעינן"]

def words : List String := paragraph10 ++ paragraph11
abbrev validPost (yoseView : Bool) (height width : Nat) : Bool := decide (height ≥ 10) && (if yoseView then decide (width ≥ 3) else decide (width ≥ 1))
abbrev postsNeeded (eliezerView : Bool) : Nat := if eliezerView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 4 = ["ר'", "יוסי", "אומר", "רחבן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 3 = ["כר\"א", "דאמר", "לחיין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 7 = ["גובהן", "עשרה", "טפחים", "ורחבן", "ועוביין", "כל", "שהוא"]) ∧
    (validPost false 10 1 = true ∧ validPost true 10 1 = false ∧ validPost true 10 3 = true ∧ validPost false 9 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 7 = ["לימא", "תנן", "סתמא", "כר\"א", "דאמר", "לחיין", "בעינן"]) ∧
    (postsNeeded true = 2 ∧ postsNeeded false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SidePostWidthOfThreeHandbreadths
