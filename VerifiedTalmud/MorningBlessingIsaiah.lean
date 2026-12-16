import VerifiedTalmud.Catalog
/-! 11b:1. The excerpt of Isaiah 45 opens the discussion of the morning blessing begun on 11a. The second clause pairs creating with darkness, distinguishing it from forming light. -/
namespace Talmud.MorningBlessingIsaiah
open Catalog

def words : List String := ["(ישעיהו", "מה,", "ז)", "יוצר", "אור", "ובורא", "חשך"]

abbrev clauses542 := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 0).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 3).take 2 = ["יוצר", "אור"]) ∧
    (clauses542.take 2 = ["יוצר", "אור"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 5).take 2 = ["ובורא", "חשך"]) ∧
    (clauses542.drop 2 = ["ובורא", "חשך"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MorningBlessingIsaiah
