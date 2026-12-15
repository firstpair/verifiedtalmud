import VerifiedTalmud.Catalog
/-! 21a:16. The first flag marks redemption by relatives, the second that it follows this order. The repeated verb includes all redemptions that are carried out in this order, by relatives. The first flag marks houses in courtyards (unwalled settlements), the second houses in walled cities. The Gemara answers that the baraita includes courtyard houses and an ancestral field, not walled-city houses or a Hebrew slave. -/
namespace Talmud.ThreefoldRedemptionVerse
open Catalog

def words : List String := ["איתיביה", "אביי", "מה", "ת\"ל", "יגאלנו", "יגאלנו", "יגאלנו", "ג'", "פעמים", "לרבות", "כל", "הגאולות", "שנגאלות", "כסדר", "הזה", "מאי", "לאו", "בתי", "ערי", "חומה", "ועבד", "עברי", "לא", "בתי", "חצרים", "ושדה", "אחוזה"]

abbrev redeemable (byKin sameOrder : Bool) : Bool := byKin && sameOrder
abbrev covered (courtyardHouse walledHouse : Bool) : Bool := courtyardHouse && !walledHouse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["לרבות", "כל", "הגאולות", "שנגאלות", "כסדר", "הזה"]) ∧
    (redeemable true o = o ∧ redeemable false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 5 = ["לא", "בתי", "חצרים", "ושדה", "אחוזה"]) ∧
    (covered true false = true ∧ covered c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreefoldRedemptionVerse
