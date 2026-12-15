import VerifiedTalmud.Catalog
/-! 57b:1. Hold the human case fixed. Compare the extension of Rabbi Shimon’s view with Rabbi Yohanan’s qualification about eligibility as an offering. Assume all independent tithe requirements are satisfied. -/
namespace Talmud.BirthByTheSideAndAnimalTithe
open Catalog

def words : List String := ["סבר", "לה", "כר\"ש", "דאמר", "יוצא", "דופן", "ולד", "מעליא", "הוא", "ודלא", "כר'", "יוחנן"]

abbrev entersPen (extendsToAnimal otherwiseFit : Bool) := extendsToAnimal && otherwiseFit

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["כר\"ש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["כר'", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["יוצא", "דופן", "ולד", "מעליא", "הוא"] ∧
     (words.drop 9).take 3 = ["ודלא", "כר'", "יוחנן"]) ∧
    (entersPen true f ≠ entersPen false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["סבר", "לה", "כר\"ש", "דאמר", "יוצא", "דופן", "ולד", "מעליא", "הוא"]) ∧
    (entersPen e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BirthByTheSideAndAnimalTithe
