import VerifiedTalmud.Catalog
/-! 12b:1. Rabbi Shmuel bar Naḥmani begins his answer at the end of 12a. He reads the location of Moses’ basket as a marsh. Isaiah pairs suf with reeds. Applying that plant sense to Exodus is the interpretive premise. Rabbi Elazar’s preceding reading takes Suf as a sea name. A plant sense in Isaiah can stand in both readings while transfer to Exodus differs. -/
namespace Talmud.TheMarshReadingOfSuf
open Catalog

def words : List String := ["אגם", "כדכתיב", "(ישעיהו", "יט,", "ו)", "קנה", "וסוף", "קמלו"]

abbrev supports899 (reedContext parallelSense : Bool) := reedContext && parallelSense

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 1 = ["אגם"]) else
  false

theorem textualCase (parallelSense : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 0).take 2 = ["אגם", "כדכתיב"] ∧
     (words.drop 5).take 3 = ["קנה", "וסוף", "קמלו"]) ∧
    (supports899 true parallelSense = true ↔ parallelSense = true) := by
  refine ⟨by decide, ?_⟩
  cases parallelSense <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 5).take 3 = ["קנה", "וסוף", "קמלו"]) ∧
    (supports899 true true = true ∧ supports899 true false = false ∧ ¬ (∀ p, supports899 true p = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl, fun h => Bool.noConfusion (h false)⟩

end Talmud.TheMarshReadingOfSuf
