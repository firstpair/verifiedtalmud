import VerifiedTalmud.Catalog
/-! 132b:13–14. The flags mark separated gifts and Rabbi Yoḥanan’s view, which Rabba bar bar Ḥana reports. Rabbi Yoḥanan compares such eating to eating untithed produce; the halakha does not follow him. “For greatness” means in the way kings eat: roasted and with mustard; both are needed. -/
namespace Talmud.PriestlyGiftsRoastedWithMustard
open Catalog

def paragraph13 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "אסור", "לאכול", "מבהמה", "שלא", "הורמה", "מתנותיה", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כל", "האוכל", "מבהמה", "שלא", "הורמה", "מתנותיה", "כאילו", "אוכל", "טבלים", "ולית", "הלכתא", "כוותיה"]
def paragraph14 : List String := ["אמר", "רב", "חסדא", "מתנות", "כהונה", "אין", "נאכלות", "אלא", "צלי", "ואין", "נאכלות", "אלא", "בחרדל", "מאי", "טעמא", "אמר", "קרא", "(במדבר", "יח,", "ח)", "למשחה", "לגדולה", "כדרך", "שהמלכים", "אוכלים"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayEat (giftsSeparated followsYochanan : Bool) : Bool := giftsSeparated || !followsYochanan
abbrev royalEating (roasted withMustard : Bool) : Bool := roasted && withMustard

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["יוחנן", "אסור"]) else
  if p = «rav-chisda» then decide ((words.drop 33).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 3 = ["כאילו", "אוכל", "טבלים"]) ∧
    (mayEat false true = false ∧ mayEat g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 37).take 8 = ["אין", "נאכלות", "אלא", "צלי", "ואין", "נאכלות", "אלא", "בחרדל"]) ∧
    (royalEating true m = m ∧ royalEating false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PriestlyGiftsRoastedWithMustard
