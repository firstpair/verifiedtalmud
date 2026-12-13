import VerifiedTalmud.Catalog
/-! 91b:12. Under Rava’s reading, restoration to life precedes healing. With distinct stages numbered in order, there is room for at least one intermediate stage between death and healing. When the endpoints differ by exactly two stage numbers, revival must occupy the intervening position. With greater separation the ordering alone need not fix its position. -/
namespace Talmud.RevivalBeforeHealing
open Catalog

def words : List String := ["רבא", "רמי", "כתיב", "(דברים", "לב,", "לט)", "אני", "אמית", "ואחיה", "וכתיב", "(דברים", "לב,", "לט)", "מחצתי", "ואני", "ארפא", "אמר", "הקב\"ה", "מה", "שאני", "ממית", "אני", "מחיה", "והדר", "מה", "שמחצתי", "ואני", "ארפא"]

def stages (death revival healing : Nat) := death < revival ∧ revival < healing

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (d r h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["אני", "אמית", "ואחיה"] ∧
     (words.drop 18).take 10 = ["מה", "שאני", "ממית", "אני", "מחיה", "והדר", "מה", "שמחצתי", "ואני", "ארפא"]) ∧
    (stages d r h → d + 2 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold stages
  omega

theorem consequence (d r h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 7 = ["אני", "מחיה", "והדר", "מה", "שמחצתי", "ואני", "ארפא"]) ∧
    (stages d r h → (h = d+2 ↔ r = d+1 ∧ h = r+1)) := by
  refine ⟨by decide, ?_⟩
  unfold stages
  omega

end Talmud.RevivalBeforeHealing
