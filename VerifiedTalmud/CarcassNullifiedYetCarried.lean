import VerifiedTalmud.Catalog
/-! 23a:5. The flags mark carcass meat and a majority of slaughtered meat. The carcass meat is nullified, since a carcass can never become slaughtered. The flags mark nullification for touch and that it is carried. Even if it does not impart impurity by touch, it imparts it by carrying. -/
namespace Talmud.CarcassNullifiedYetCarried
open Catalog

def words : List String := ["והאמר", "רב", "חסדא", "נבילה", "בטילה", "בשחוטה", "שאי", "אפשר", "לנבילה", "שתיעשה", "שחוטה", "נהי", "דבמגע", "לא", "מטמא", "לטמא", "במשא"]

abbrev nullified (carcass majoritySlaughtered : Bool) : Bool := carcass && majoritySlaughtered
abbrev impartsByCarrying (nullifiedForTouch carried : Bool) : Bool := carried || !nullifiedForTouch

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 3 = ["נבילה", "בטילה", "בשחוטה"]) ∧
    (nullified true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 2 = ["לטמא", "במשא"]) ∧
    (impartsByCarrying n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CarcassNullifiedYetCarried
