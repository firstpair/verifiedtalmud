import VerifiedTalmud.Catalog
/-! 33a:10–11. Rav Zevid compares the act to throwing water into mud. The flag records that the liquid goes to waste. The two cases differ in whether the wine goes to waste. -/
namespace Talmud.WineLostInSalt
open Catalog

def paragraph10 : List String := ["רב", "זביד", "אמר", "לעולם", "כדקאמרת", "מעיקרא", "והכא", "בעידנא", "דקא", "שדי", "ליה", "נעשה", "כזורק", "מים", "לטיט", "אמר", "רב", "פפי", "ש\"מ", "מדרב", "זביד", "האי", "עובד", "כוכבים", "דשדא", "חמרא", "לבי", "מילחי", "דישראל", "שרי"]
def paragraph11 : List String := ["מתקיף", "לה", "רב", "אשי", "מי", "דמי", "התם", "קאזיל", "לאיבוד", "הכא", "לא", "קאזיל", "לאיבוד"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (goingToWaste : Bool) := goingToWaste

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 1 = ["זביד"]) else
  if p = «rav-pappi» then decide ((words.drop 17).take 1 = ["פפי"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 1 = ["אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 4 = ["נעשה", "כזורק", "מים", "לטיט"]) ∧
    (permitted w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 7 = ["התם", "קאזיל", "לאיבוד", "הכא", "לא", "קאזיל", "לאיבוד"]) ∧
    (permitted a ≠ permitted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WineLostInSalt
