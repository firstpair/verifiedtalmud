import VerifiedTalmud.Catalog
/-! 111a:27. Options: 0 unsupported sitting, 1 standing, 2 the other position the Gemara substitutes. No: standing harms the heart. -/
namespace Talmud.SittingWithoutSupport
open Catalog

def words : List String := ["כל", "ישיבה", "שאין", "עמה", "סמיכה", "עמידה", "נוחה", "הימנה", "עמידה", "ס\"ד", "והאמרת", "עמידה", "קשה", "ללב", "אלא", "ישיבה"]

abbrev standingHarmsHeart2530 : Bool := true
abbrev betterThanUnsupported2530 (option : Nat) : Bool := option == 2

theorem textualCase  :
    ((words.drop 0).take 8 = ["כל", "ישיבה", "שאין", "עמה", "סמיכה", "עמידה", "נוחה", "הימנה"]) ∧
    (betterThanUnsupported2530 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["עמידה", "ס\"ד", "והאמרת", "עמידה", "קשה", "ללב"]) ∧
    (standingHarmsHeart2530 = true ∧ betterThanUnsupported2530 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SittingWithoutSupport
