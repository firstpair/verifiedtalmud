import VerifiedTalmud.Catalog
/-! 46b:1. Rabbi Yoḥanan asks about the three mentions on 46a. In this derivation the peace offering detail teaches the class of altar offerings as a whole. For ordinary edible items the third step is unnecessary. Hold impurity and eating fixed. The extension adds exactly those altar items not normally eaten, such as frankincense, once the class has been established. -/
namespace Talmud.ThreeMentionsOfKaretForSacredFoods
open Catalog

def words : List String := ["אחת", "לכלל", "ואחת", "לפרט", "ואחת", "לדברים", "שאינן", "נאכלין"]

abbrev covered976 (general detail extension edible : Bool) := general && detail && (edible || extension)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["אחת", "לכלל"]) else
  false

theorem textualCase (g d x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אחת", "לכלל", "ואחת", "לפרט"]) ∧
    (covered976 g d x true = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> cases x <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["ואחת", "לדברים", "שאינן", "נאכלין"]) ∧
    (covered976 true true true e ≠ covered976 true true false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeMentionsOfKaretForSacredFoods
