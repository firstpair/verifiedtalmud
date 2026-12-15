import VerifiedTalmud.Catalog
/-! 53a:9. Model distinct parties reached. The suggestion transfers Rabba bar Rav Huna’s all-brothers requirement to the parallel case of multiple women. Use a weak reading requiring at least one act per case as a countermodel to the grammatical inference. This does not settle the underlying law. -/
namespace Talmud.ThePluralAndTheProposedSupportForRabba
open Catalog

def words : List String := ["גט", "לזו", "וגט", "לזו", "כו':", "לימא", "מסייע", "ליה", "לרבה", "בר", "רב", "הונא", "דאמר", "רבה", "בר", "רב", "הונא", "חליצה", "פסולה", "צריכה", "לחזר", "על", "כל", "האחין", "מאי", "צריכות", "צריכות", "דעלמא:"]

abbrev sufficient (allRequired : Bool) (parties acts : Nat) := if allRequired then parties ≤ acts else 1 ≤ acts

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 13).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 17).take 7 = ["חליצה", "פסולה", "צריכה", "לחזר", "על", "כל", "האחין"]) ∧
    (¬ sufficient true n 1 ↔ 1 < n) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]

theorem consequence  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 24).take 4 = ["מאי", "צריכות", "צריכות", "דעלמא:"]) ∧
    (sufficient false 2 1 ∧ ¬ sufficient true 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePluralAndTheProposedSupportForRabba
