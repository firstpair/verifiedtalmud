import VerifiedTalmud.Catalog
/-! 59b:12–14. Two belts are unusual: one belt is worn, the rest is a burden. Rav Safra compares the all-metal belt to the belt of kings. The first flag marks short straps for tying and the second a short cloak. Rav Ashi permits it only with straps. -/
namespace Talmud.TwoBeltsAndTheShortCloak
open Catalog

def paragraph12 : List String := ["ואיכא", "דאמרי", "דאניסכא", "ואמר", "רב", "ספרא", "מידי", "דהוה", "אאבנט", "של", "מלכים"]
def paragraph13 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "קמרא", "עילוי", "המיינא", "מאי", "א\"ל", "תרי", "המייני", "קאמרת"]
def paragraph14 : List String := ["אמר", "רב", "אשי", "האי", "רסוקא", "אי", "אית", "ליה", "מפרחייתא", "שרי", "ואי", "לא", "אסיר:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev burdens (belts : Nat) : Nat := belts - 1
abbrev cloakPermitted (straps shortCloak : Bool) := !shortCloak || straps

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 3).take 3 = ["ואמר", "רב", "ספרא"]) else
  if p = «ravina-(i)» then decide ((words.drop 12).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-safra» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 3 = ["תרי", "המייני", "קאמרת"]) ∧
    (burdens 2 = 1 ∧ burdens (n + 1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold burdens
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 10 = ["האי", "רסוקא", "אי", "אית", "ליה", "מפרחייתא", "שרי", "ואי", "לא", "אסיר:"]) ∧
    (cloakPermitted s true = s ∧ cloakPermitted s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoBeltsAndTheShortCloak
