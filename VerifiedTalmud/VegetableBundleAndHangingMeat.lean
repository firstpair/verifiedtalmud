import VerifiedTalmud.Catalog
/-! 140b:2–3. If it is fit for animal food it may be moved; otherwise not. A hanger for meat may be moved; one for fish may not. -/
namespace Talmud.VegetableBundleAndHangingMeat
open Catalog

def paragraph2 : List String := ["אמר", "רב", "חסדא", "האי", "כישתא", "דירקא", "אי", "חזיא", "למאכל", "בהמה", "שרי", "לטלטולי", "ואי", "לא", "אסיר"]
def paragraph3 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "האי", "תליא", "דבשרא", "שרי", "לטלטולי", "דכוורי", "אסיר"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayMoveBundle (fitForAnimals setAside : Bool) := fitForAnimals && !setAside
abbrev mayMoveHanging (isMeat isFish : Bool) := isMeat && !isFish

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 17).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 9 = ["אי", "חזיא", "למאכל", "בהמה", "שרי", "לטלטולי", "ואי", "לא", "אסיר"]) ∧
    (mayMoveBundle f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 7 = ["האי", "תליא", "דבשרא", "שרי", "לטלטולי", "דכוורי", "אסיר"]) ∧
    (mayMoveHanging true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VegetableBundleAndHangingMeat
