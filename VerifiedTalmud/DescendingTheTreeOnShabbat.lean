import VerifiedTalmud.Catalog
/-! 100a:21–22. The first flag marks Rabbi Eliezer’s view, the second that the act is a mitzva. On Rabbi Yehoshua’s view, sitting and not acting is better, so he stays. ר"א is Rabbi Eliezer, the disputant of Rabbi Yehoshua on “arise and act”. No: Rabbi Eliezer prefers acting only where a mitzva is done; coming down from a tree is not one. -/
namespace Talmud.DescendingTheTreeOnShabbat
open Catalog

def paragraph21 : List String := ["לר\"א", "דאמר", "התם", "קום", "עשה", "עדיף", "ה\"נ", "ירד", "לר'", "יהושע", "דאמר", "התם", "שב", "ואל", "תעשה", "עדיף", "ה\"נ", "לא", "ירד"]
def paragraph22 : List String := ["דילמא", "לא", "היא", "ע\"כ", "לא", "קאמר", "ר\"א", "התם", "קום", "עשה", "עדיף", "אלא", "דקא", "עביד", "מצוה", "אבל", "הכא", "דלא", "עביד", "מצוה", "ה\"נ", "לא", "ירד"]

def words : List String := paragraph21 ++ paragraph22
abbrev descends (followsEliezer doingMitzva : Bool) : Bool := followsEliezer && doingMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["לר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 2 = ["לר'", "יהושע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 11 = ["לר'", "יהושע", "דאמר", "התם", "שב", "ואל", "תעשה", "עדיף", "ה\"נ", "לא", "ירד"]) ∧
    (descends false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 30).take 9 = ["אלא", "דקא", "עביד", "מצוה", "אבל", "הכא", "דלא", "עביד", "מצוה"]) ∧
    (descends true false = false ∧ descends true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DescendingTheTreeOnShabbat
