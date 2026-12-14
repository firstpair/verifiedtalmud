import VerifiedTalmud.Catalog
/-! 80b:9. The inputs count men and women; the flag marks Abba Shaul’s leniency. One woman with two men may bury him, but not one man with two women, because of seclusion. Abba Shaul permits even one man with two women. -/
namespace Talmud.BurialOfAnInfantWithinThirtyDays
open Catalog

def words : List String := ["נימא", "מתני'", "דלא", "כאבא", "שאול", "דתניא", "כל", "שלשים", "יום", "יוצא", "בחיק", "ונקבר", "באשה", "אחת", "ושני", "אנשים", "אבל", "לא", "באיש", "אחד", "ושתי", "נשים", "אבא", "שאול", "אומר", "אף", "באיש", "אחד", "ושתי", "נשים"]

abbrev permitted (men women : Nat) (lenient : Bool) : Bool := decide (men ≥ 2 ∧ women ≥ 1) || (lenient && decide (men ≥ 1 ∧ women ≥ 2))

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 22).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 11).take 5 = ["ונקבר", "באשה", "אחת", "ושני", "אנשים"]) ∧
    (permitted 2 1 false = true ∧ permitted 1 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 22).take 8 = ["אבא", "שאול", "אומר", "אף", "באיש", "אחד", "ושתי", "נשים"]) ∧
    (permitted 1 2 true = true ∧ permitted 1 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurialOfAnInfantWithinThirtyDays
