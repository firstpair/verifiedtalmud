import VerifiedTalmud.Catalog
/-! 40b:1. The flag says whether he jingles the coins. A bill of emancipation. -/
namespace Talmud.JingleTheCoins
open Catalog

def words : List String := ["ומקרקיש", "ליה", "זוזי", "וכתב", "ליה", "גיטא", "דחירותא", "על", "שמיה"]

abbrev freed2915 (jingles : Bool) : Bool := jingles

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומקרקיש", "ליה", "זוזי"]) ∧
    (freed2915 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["וכתב", "ליה", "גיטא", "דחירותא", "על", "שמיה"]) ∧
    (freed2915 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JingleTheCoins
