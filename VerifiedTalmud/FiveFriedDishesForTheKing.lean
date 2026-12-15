import VerifiedTalmud.Catalog
/-! 104b:11. Five kinds of frying, as Rabbi Yitzḥak says, like a king who asks a poor friend for five fried dishes. A king who knew his friend was poor asked for five fried dishes, so that he could enjoy his gift. -/
namespace Talmud.FiveFriedDishesForTheKing
open Catalog

def words : List String := ["אמר", "ר'", "יצחק", "מה", "נשתנית", "מנחה", "שנאמר", "בה", "חמשה", "מיני", "טיגון", "הללו", "משל", "למלך", "בשר", "ודם", "שעשה", "לו", "אוהבו", "סעודה", "ויודע", "בו", "שהוא", "עני", "אמר", "לו", "עשה", "לי", "מן", "חמשה", "מיני", "טיגון", "כדי", "שאהנה", "ממך:"]

abbrev kinds (fried baked : Nat) : Nat := fried + baked
abbrev teller : Person := «rabbi-yitzhak»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 8 = ["מה", "נשתנית", "מנחה", "שנאמר", "בה", "חמשה", "מיני", "טיגון"]) ∧
    (kinds 5 0 = 5 ∧ teller = «rabbi-yitzhak») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 12).take 4 = ["משל", "למלך", "בשר", "ודם"]) ∧
    (kinds 4 1 = 5 ∧ teller = «rabbi-yitzhak») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveFriedDishesForTheKing
