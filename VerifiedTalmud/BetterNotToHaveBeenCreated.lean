import VerifiedTalmud.Catalog
/-! 13b:14. In half-years, five. Better not to have been created; now that he is, let him examine his deeds. -/
namespace Talmud.BetterNotToHaveBeenCreated
open Catalog

def words : List String := ["ת\"ר", "שתי", "שנים", "ומחצה", "נחלקו", "ב\"ש", "וב\"ה", "הללו", "אומרים", "נוח", "לו", "לאדם", "שלא", "נברא", "יותר", "משנברא", "והללו", "אומרים", "נוח", "לו", "לאדם", "שנברא", "יותר", "משלא", "נברא", "נמנו", "וגמרו", "נוח", "לו", "לאדם", "שלא", "נברא", "יותר", "משנברא", "עכשיו", "שנברא", "יפשפש", "במעשיו", "ואמרי", "לה", "ימשמש", "במעשיו"]

abbrev better2510 (created : Bool) : Bool := !created
abbrev years2510 : Nat := 5

theorem textualCase  :
    ((words.drop 1).take 6 = ["שתי", "שנים", "ומחצה", "נחלקו", "ב\"ש", "וב\"ה"]) ∧
    (years2510 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 9 = ["נמנו", "וגמרו", "נוח", "לו", "לאדם", "שלא", "נברא", "יותר", "משנברא"]) ∧
    (better2510 false = true ∧ better2510 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetterNotToHaveBeenCreated
