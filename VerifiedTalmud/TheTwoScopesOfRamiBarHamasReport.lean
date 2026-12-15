import VerifiedTalmud.Catalog
/-! 112a:4. The broader report carries the explanation over to the mishna as well. The flag records use of Rami’s distinct explanation. On the narrower transmission he follows Rava for the baraita. -/
namespace Talmud.TheTwoScopesOfRamiBarHamasReport
open Catalog

def words : List String := ["מאן", "דמתני", "לה", "אברייתא", "כ\"ש", "אמתניתין", "מאן", "דמתני", "לה", "אמתניתין", "אבל", "אברייתא", "רמי", "בר", "חמא", "כרבא", "מתני", "לה"]

abbrev voices := [«rami-b-hama»,«rava»]
abbrev usesRami (broad baraita : Bool) := broad || !baraita

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 12).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["כרבא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["מאן", "דמתני", "לה", "אברייתא", "כ\"ש", "אמתניתין"]) ∧
    (voices.Nodup ∧ usesRami true true = true ∧ usesRami true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 12 = ["מאן", "דמתני", "לה", "אמתניתין", "אבל", "אברייתא", "רמי", "בר", "חמא", "כרבא", "מתני", "לה"]) ∧
    (usesRami true b ≠ usesRami false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheTwoScopesOfRamiBarHamasReport
