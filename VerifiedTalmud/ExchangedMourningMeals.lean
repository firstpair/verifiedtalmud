import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27b:11. Rabbah and Rav Yosef exchange meals under the first-day restriction transmitted from Rav.
MODEL: Assume distinct original suppliers and an assignment of one meal to each. Test only the prohibition of one’s own food on the first day.
-/
namespace Talmud.ExchangedMourningMeals
open Catalog

def test (v w : Person) (a b x y : Nat) := v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∧ (a≠b ∧ (x=a ∨ x=b) ∧ (y=a ∨ y=b) ∧ x≠a ∧ y≠b)

def attribution11 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "אבל", "יום", "ראשון", "אסור", "לאכול", "לחם", "משלו", "מדאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "ולחם", "אנשים", "לא", "תאכל", "רבה", "ורב", "יוסף", "מחלפי", "סעודתייהו", "להדדי"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution11.drop 3).take 3 = ["אמר", "רב", "אבל"]) else
  if p = «ezekiel» then decide ((attribution11.drop 15).take 1 = ["ליחזקאל"]) else
  false

theorem criterion (a b x y : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b x y) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ezekiel» = true) ∧
    (x=b ∧ y=a ∧ x≠y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b x y) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ezekiel» = true) ∧
    (test «rabbah-b-nachmani» «rav-yosef-b-chiyya» x y a b ∧ ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b y x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.ExchangedMourningMeals
