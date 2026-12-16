import VerifiedTalmud.Catalog
/-! 42b:11. Rabbi Naḥum and Rabbi Abbahu continue the exchange introduced immediately above. Record the express preference for the anonymous Mishna over a dispute in the baraita. Restrict the test to one anonymous source and one dispute. Only the Mishna can supply the first answer’s premise. The reply to the reverse question continues on 43a. -/
namespace Talmud.WhichCollectionLeavesTheRulingAnonymous
open Catalog

def words : List String := ["סתמא", "דמתני'", "ומחלוקת", "בברייתא", "מאי", "א\"ל", "הלכה", "כסתם", "מחלוקת", "במתני'", "וסתמא", "בברייתא", "מאי", "א\"ל"]

abbrev controls940 (mishnaAnon baraitaAnon : Bool) := mishnaAnon && !baraitaAnon

def inPassage (p : Person) : Bool :=
  if p = «rebbi-nahum» then decide ((words.drop 0).take 2 = ["סתמא", "דמתני'"]) else
  if p = «rabbi-abahu» then decide ((words.drop 5).take 1 = ["א\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-nahum» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 8 = ["סתמא", "דמתני'", "ומחלוקת", "בברייתא", "מאי", "א\"ל", "הלכה", "כסתם"]) ∧
    (controls940 true false = true ∧ controls940 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m b : Bool) :
    (inPassage «rebbi-nahum» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 6 = ["מחלוקת", "במתני'", "וסתמא", "בברייתא", "מאי", "א\"ל"]) ∧
    (m ≠ b → (controls940 m b = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.WhichCollectionLeavesTheRulingAnonymous
