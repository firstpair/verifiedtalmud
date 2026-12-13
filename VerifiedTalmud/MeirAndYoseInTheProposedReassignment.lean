import VerifiedTalmud.Catalog
/-! 71a:11. The proposal groups Meir and Yose together. Their identities differ, so the shared answer cannot identify Meir uniquely. Yehuda appears in the other group. Of Meir, Yose and Yehuda, only Yehuda falls outside the proposed first pair. This is a property of the proposed reassignment under discussion. -/
namespace Talmud.MeirAndYoseInTheProposedReassignment
open Catalog

def words : List String := ["אימא", "רבי", "מאיר", "ורבי", "יוסי", "אומרים", "הוא", "נותן", "רבי", "יהודה", "ורבי", "אלעזר", "אומרים", "היא", "נתנה", "וסבר", "רבי", "יהודה", "היא", "נתנה", "והתנן", "רבי", "יהודה", "אומר", "בישראל", "יום", "אחד", "יקיים"]

def hisAction (p : Person) := p = «rabbi-meir» ∨ p = «rabbi-yose-b-chalafta»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["אימא", "רבי", "מאיר", "ורבי", "יוסי", "אומרים", "הוא", "נותן"] ∧
     (words.drop 8).take 7 = ["רבי", "יהודה", "ורבי", "אלעזר", "אומרים", "היא", "נתנה"]) ∧
    (hisAction «rabbi-meir» ∧ hisAction «rabbi-yose-b-chalafta» ∧ «rabbi-meir» ≠ «rabbi-yose-b-chalafta» ∧ ¬ hisAction «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  unfold hisAction; decide

theorem consequence (p : Person) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 5 = ["וסבר", "רבי", "יהודה", "היא", "נתנה"] ∧
     (words.drop 21).take 7 = ["רבי", "יהודה", "אומר", "בישראל", "יום", "אחד", "יקיים"]) ∧
    (p = «rabbi-meir» ∨ p = «rabbi-yose-b-chalafta» ∨ p = «rabbi-yehudah-b-ilai» → (¬ hisAction p ↔ p = «rabbi-yehudah-b-ilai»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl|rfl) <;> unfold hisAction <;> decide

end Talmud.MeirAndYoseInTheProposedReassignment
