import VerifiedTalmud.Catalog
/-! 125b:6–7. The first flag marks overlying within a handbreadth of the impurity, the second Rava’s view. Abaye: below a handbreadth it is a tent of touching, above it a mere tent. The flags are as before. Rava: even above a handbreadth Rabbi Yosei calls it touching; a mere tent is only one formed by extension. -/
namespace Talmud.TentAboveAHandbreadth
open Catalog

def paragraph6 : List String := ["והא", "קתני", "נוגע", "והא", "קתני", "מאהיל", "אמר", "אביי", "למטה", "מטפח", "אהל", "נגיעה", "למעלה", "מטפח", "אהל", "גרידא"]
def paragraph7 : List String := ["רבא", "אמר", "אפילו", "למעלה", "מטפח", "נמי", "אהל", "נגיעה", "הוא", "והיכי", "דמי", "אהל", "גרידא", "בהמשכה"]

def words : List String := paragraph6 ++ paragraph7
abbrev calledTouching (belowHandbreadth ravaView : Bool) : Bool := belowHandbreadth || ravaView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 3 = ["אמר", "אביי", "למטה"]) else
  if p = «rava» then decide ((words.drop 16).take 3 = ["רבא", "אמר", "אפילו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 8 = ["למטה", "מטפח", "אהל", "נגיעה", "למעלה", "מטפח", "אהל", "גרידא"]) ∧
    (calledTouching b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 7 = ["אפילו", "למעלה", "מטפח", "נמי", "אהל", "נגיעה", "הוא"]) ∧
    (calledTouching b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TentAboveAHandbreadth
