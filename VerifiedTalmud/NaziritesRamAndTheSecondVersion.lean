import VerifiedTalmud.Catalog
/-! 98b:4. In the first formulation the rule holds by all opinions; in the second only according to Rabbi Shimon ben Yoḥai; the flags mark the first formulation and Rabbi Shimon’s view. Rabbi Shimon ben Yoḥai; anyone the model marks as its authority is he. -/
namespace Talmud.NaziritesRamAndTheSecondVersion
open Catalog

def words : List String := ["ללישנא", "קמא", "אליבא", "דדברי", "הכל", "ללישנא", "בתרא", "אליבא", "דרבי", "שמעון", "בן", "יוחאי"]

abbrev holds (firstVersion shimonView : Bool) : Bool := firstVersion || shimonView
abbrev accordingTo (p : Person) : Bool := decide (p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["שמעון", "בן", "יוחאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["ללישנא", "קמא", "אליבא", "דדברי", "הכל"]) ∧
    (holds true s = true ∧ holds false true = true ∧ holds false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 3 = ["שמעון", "בן", "יוחאי"]) ∧
    (∀ p : Person, accordingTo p = true → p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.NaziritesRamAndTheSecondVersion
