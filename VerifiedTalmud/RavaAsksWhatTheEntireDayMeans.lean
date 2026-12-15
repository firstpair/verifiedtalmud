import VerifiedTalmud.Catalog
/-! 13b:8. Rava sets the earlier interpretation aside and asks anew what “the entire day” means; the flags mark rejecting the first reading and posing the question. Rava; anyone the model marks as asking is he. -/
namespace Talmud.RavaAsksWhatTheEntireDayMeans
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "מאי", "כל", "היום"]

abbrev reinterprets (rejectsFirst asks : Bool) : Bool := rejectsFirst && asks
abbrev asker (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["מאי", "כל", "היום"]) ∧
    (reinterprets true true = true ∧ reinterprets false q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 2 = ["אמר", "רבא"]) ∧
    (∀ p : Person, asker p = true → p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavaAsksWhatTheEntireDayMeans
