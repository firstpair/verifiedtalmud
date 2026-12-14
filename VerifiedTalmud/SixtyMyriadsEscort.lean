import VerifiedTalmud.Catalog
/-! 29a:3. A myriad is ten thousand. Rav Sheshet states that there is no measure in this case. Every proposed number is exceeded by a larger one. -/
namespace Talmud.SixtyMyriadsEscort
open Catalog

def words : List String := ["רב", "ששת", "אמר", "כנתינתה", "כך", "נטילתה", "מה", "נתינתה", "בששים", "ריבוא", "אף", "נטילתה", "בס'", "ריבוא", "ה\"מ", "למאן", "דקרי", "ותני", "אבל", "למאן", "דמתני", "לית", "ליה", "שיעורא"]

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 1 = ["ששת"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 6 = ["מה", "נתינתה", "בששים", "ריבוא", "אף", "נטילתה"]) ∧
    (r = 10000 → 60*r = 600000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 6 = ["אבל", "למאן", "דמתני", "לית", "ליה", "שיעורא"]) ∧
    (n < n + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixtyMyriadsEscort
