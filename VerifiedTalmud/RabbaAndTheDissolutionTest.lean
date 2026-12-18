import VerifiedTalmud.Catalog
/-! 22b:1. Compare the objection with the result for the tested dried material, assuming dry blood carries impurity. Failure to dissolve identifies a separate entity. Within this test impurity therefore requires both the dry blood premise and exclusion of the distinct entity. -/
namespace Talmud.RabbaAndTheDissolutionTest
open Catalog

def words : List String := ["אם", "נמוחו", "טמאה", "אי", "הכי", "בלא", "נמוחו", "נמי", "אמר", "רבה", "כי", "לא", "נמוחו", "בריה", "בפני", "עצמה", "היא"]

abbrev impurity1460 (dryCounts dissolves : Bool) := dryCounts && dissolves
abbrev distinct1460 (dissolves : Bool) := !dissolves

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 1 = ["רבה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 8 = ["אם", "נמוחו", "טמאה", "אי", "הכי", "בלא", "נמוחו", "נמי"]) ∧
    (impurity1460 true d ≠ true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 7 = ["כי", "לא", "נמוחו", "בריה", "בפני", "עצמה", "היא"]) ∧
    (impurity1460 c d = true ↔ c = true ∧ distinct1460 d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.RabbaAndTheDissolutionTest
