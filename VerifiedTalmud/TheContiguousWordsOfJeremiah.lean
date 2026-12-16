import VerifiedTalmud.Catalog
/-! 14b:1. Jeremiah supplies the verse. The preceding page introduces it as the reason for Rabbi Yehuda’s rule. Model only the adjacency of the divine designation and truth in the verse. -/
namespace Talmud.TheContiguousWordsOfJeremiah
open Catalog

def words : List String := ["(ירמיהו", "י,", "י)", "וה'", "אלהים", "אמת"]

abbrev adjacent563 (insertions : List String) := ["אלהים"] ++ insertions ++ ["אמת"]

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 0).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 3).take 3 = ["וה'", "אלהים", "אמת"]) ∧
    (adjacent563 [] = ["אלהים","אמת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (xs : List String) :
    (inPassage «jeremiah» = true ∧
     (words.drop 3).take 3 = ["וה'", "אלהים", "אמת"]) ∧
    ((adjacent563 xs).length = 2 ↔ xs = []) := by
  refine ⟨by decide, ?_⟩
  simp [adjacent563]

end Talmud.TheContiguousWordsOfJeremiah
