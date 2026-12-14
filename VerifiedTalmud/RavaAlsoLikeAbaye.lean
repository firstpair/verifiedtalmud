import VerifiedTalmud.Catalog
/-! 72b:12. On this version Rava also holds that a conspiring witness is disqualified retroactively. The numbers are sample days of the testimony and of the refutation. On the retroactive view he is disqualified from the day of his testimony. -/
namespace Talmud.RavaAlsoLikeAbaye
open Catalog

def words : List String := ["איכא", "דאמרי", "רבא", "נמי", "כאביי", "סבירא", "ליה", "דאמר", "למפרע", "הוא", "נפסל", "והכא", "היינו", "טעמיה", "דרבא"]

def retroactive (p : Person) : Bool := decide (p = «abaye») || decide (p = «rava»)
abbrev disqualifiedFrom (isRetroactive : Bool) (testimonyDay refutationDay : Nat) : Nat := if isRetroactive then testimonyDay else refutationDay

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["רבא", "נמי", "כאביי"]) else
  if p = «abaye» then decide ((words.drop 4).take 3 = ["כאביי", "סבירא", "ליה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["רבא", "נמי", "כאביי", "סבירא", "ליה"]) ∧
    (retroactive «rava» = retroactive «abaye» ∧ retroactive «abaye» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["דאמר", "למפרע", "הוא", "נפסל"]) ∧
    (disqualifiedFrom (retroactive «abaye») 1 5 = 1 ∧ disqualifiedFrom false 1 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAlsoLikeAbaye
