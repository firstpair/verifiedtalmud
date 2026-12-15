import VerifiedTalmud.Catalog
/-! 4a:9–10. God meant to redeem them through loss of money in this world so that they merit the World-to-Come; the flags mark the present loss and the future gain. God afflicts them in this world to strengthen their arms for the World-to-Come, yet they think evil of Him; ingratitude is speaking evil of what was meant for good. -/
namespace Talmud.RedeemedButTheySpokeLies
open Catalog

def paragraph9 : List String := ["והיינו", "דאמר", "ר'", "אבא", "מאי", "דכתיב", "(הושע", "ז,", "יג)", "ואנכי", "אפדם", "והמה", "דברו", "עלי", "כזבים", "אני", "אמרתי", "אפדם", "בממונם", "בעוה\"ז", "כדי", "שיזכו", "לעולם", "הבא", "והמה", "דברו", "עלי", "כזבים"]
def paragraph10 : List String := ["והיינו", "דאמר", "רב", "פפי", "משמיה", "דרבא", "מאי", "דכתיב", "(הושע", "ז,", "טו)", "ואני", "יסרתי", "חזקתי", "זרועותם", "ואלי", "יחשבו", "רע", "אמר", "הקב\"ה", "אני", "אמרתי", "איסרם", "ביסורין", "בעולם", "הזה", "כדי", "שיחזקו", "זרועותם", "לעוה\"ב", "ואלי", "יחשבו", "רע"]

def words : List String := paragraph9 ++ paragraph10
abbrev meantForGood (lossNow futureGain : Bool) : Bool := lossNow && futureGain
abbrev ingratitude (meant speaksEvil : Bool) : Bool := meant && speaksEvil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 3 = ["דאמר", "ר'", "אבא"]) else
  if p = «rav-pappi» then decide ((words.drop 29).take 3 = ["דאמר", "רב", "פפי"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 4 = ["כדי", "שיזכו", "לעולם", "הבא"]) ∧
    (meantForGood true true = true ∧ meantForGood false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 6 = ["אני", "אמרתי", "איסרם", "ביסורין", "בעולם", "הזה"]) ∧
    (ingratitude (meantForGood true true) s = s ∧ ingratitude false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RedeemedButTheySpokeLies
