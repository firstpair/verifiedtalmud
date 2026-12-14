import VerifiedTalmud.Catalog
/-! 46a:9–10. A true flag means the slave is held firmly in the water. Count Ravina and Rav Aḥa son of Rava once each. Ravina is not linked in Lean because the catalog lists two people of that name. -/
namespace Talmud.SlaveImmersionGrip
open Catalog

def paragraph9 : List String := ["אמר", "שמואל", "וצריך", "לתקפו", "במים"]
def paragraph10 : List String := ["כי", "האי", "דמנימין", "עבדיה", "דרב", "אשי", "בעא", "לאטבולי", "מסריה", "ניהלייהו", "לרבינא", "ולרב", "אחא", "ברי'", "דרבא", "אמר", "להו", "חזו", "דמינייכו", "קבעית", "ליה", "רמו", "ליה", "ארויסא", "בצואריה", "ארפו", "ליה", "וצמצמו", "ליה"]

def words : List String := paragraph9 ++ paragraph10
abbrev secured (held : Bool) := held

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["דרב", "אשי"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 16).take 2 = ["ולרב", "אחא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 2).take 3 = ["וצריך", "לתקפו", "במים"]) ∧
    (secured h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 13).take 5 = ["מסריה", "ניהלייהו", "לרבינא", "ולרב", "אחא"]) ∧
    (r = 1 → a = 1 → r + a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SlaveImmersionGrip
