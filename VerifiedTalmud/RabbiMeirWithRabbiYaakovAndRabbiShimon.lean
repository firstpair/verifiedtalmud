import VerifiedTalmud.Catalog
/-! 34a:9. The first flag marks return after the verdict and the second Rabbi Ya’akov’s view, which Rabbi Meir shares. The catalog lists the tanna Rabbi Ya’akov under Ya’akov ben Korshai. The first flag marks that it causes a monetary loss; the second marks Rabbi Shimon’s view, which Rabbi Meir also holds. Rabbi Shimon, abbreviated here, is not linked. -/
namespace Talmud.RabbiMeirWithRabbiYaakovAndRabbiShimon
open Catalog

def words : List String := ["ורבי", "מאיר", "סבר", "לה", "כר'", "יעקב", "וסבר", "לה", "כר\"ש", "סבר", "לה", "כר'", "יעקב", "דאמר", "אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעליו", "מוחזר", "וסבר", "לה", "כר\"ש", "דאמר", "דבר", "הגורם", "לממון", "כממון", "דמי"]

abbrev returned (afterVerdict yaakovView : Bool) := !afterVerdict || yaakovView
abbrev countsAsMoney (causesMoney shimonView : Bool) := causesMoney && shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["ורבי", "מאיר", "סבר"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 11).take 3 = ["כר'", "יעקב", "דאמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 14).take 7 = ["אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעליו", "מוחזר"]) ∧
    (returned true y = y ∧ returned false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 25).take 5 = ["דבר", "הגורם", "לממון", "כממון", "דמי"]) ∧
    (countsAsMoney c s = true ↔ (c = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.RabbiMeirWithRabbiYaakovAndRabbiShimon
