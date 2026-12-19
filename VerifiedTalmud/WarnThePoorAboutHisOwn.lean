import VerifiedTalmud.Catalog
/-! 12a:3. He uses it otherwise. To warn the poor man about his own. -/
namespace Talmud.WarnThePoorAboutHisOwn
open Catalog

def words : List String := ["ור\"א", "האי", "לא", "תלקט", "מאי", "עביד", "ליה", "מיבעי", "ליה", "להזהיר", "לעני", "על", "שלו:"]

abbrev warnsPoor3550 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ור\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["האי", "לא", "תלקט", "מאי", "עביד", "ליה"]) ∧
    (warnsPoor3550 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 6 = ["מיבעי", "ליה", "להזהיר", "לעני", "על", "שלו:"]) ∧
    (warnsPoor3550 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarnThePoorAboutHisOwn
