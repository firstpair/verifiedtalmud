import VerifiedTalmud.Catalog
/-! 7b:12. The question is followed by a speech verb and Rav Yehuda’s two-word name. The two abbreviations exhaust the fragment after the attribution. Later blessing texts are outside the citation. -/
namespace Talmud.YehudahIntroducesTheBlessings
open Catalog

def words : List String := ["מאי", "מברך", "אמר", "רב", "יהודה", "בא\"י", "אמ\"ה"]

abbrev formula := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["מאי", "מברך", "אמר", "רב", "יהודה"]) ∧
    ((words.drop 2).take 3 = ["אמר","רב","יהודה"] ∧ words.take 2 = ["מאי","מברך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 2 = ["בא\"י", "אמ\"ה"]) ∧
    (formula.length = 2 ∧ formula.head? ≠ formula.getLast? ∧ words.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahIntroducesTheBlessings
