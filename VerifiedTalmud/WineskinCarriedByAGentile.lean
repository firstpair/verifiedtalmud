import VerifiedTalmud.Catalog
/-! 60a:4–5. The first flag marks a full wineskin, the second Rav Ashi’s ruling. Rav Pappa permits a full wineskin, which does not shake, and forbids one partly empty. The flags are as before. Rav Ashi permits a wineskin whether full or not, as one does not pour libations that way. -/
namespace Talmud.WineskinCarriedByAGentile
open Catalog

def paragraph4 : List String := ["אמר", "רב", "פפא", "האי", "עובד", "כוכבים", "דדרי", "זיקא", "וקאזיל", "ישראל", "אחוריה", "מליא", "שרי", "דלא", "מקרקש", "חסירא", "אסיר", "דלמא", "מקרקש", "כובא", "מליא", "אסיר", "דלמא", "נגע", "חסירא", "שרי", "דלא", "נגע"]
def paragraph5 : List String := ["רב", "אשי", "אמר", "זיקא", "בין", "מליא", "ובין", "חסירא", "שרי", "מ\"ט", "אין", "דרך", "ניסוך", "בכך"]

def words : List String := paragraph4 ++ paragraph5
abbrev skinPermitted (full ashiRule : Bool) : Bool := full || ashiRule

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "האי"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 6 = ["מליא", "שרי", "דלא", "מקרקש", "חסירא", "אסיר"]) ∧
    (skinPermitted f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 6 = ["זיקא", "בין", "מליא", "ובין", "חסירא", "שרי"]) ∧
    (skinPermitted f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WineskinCarriedByAGentile
