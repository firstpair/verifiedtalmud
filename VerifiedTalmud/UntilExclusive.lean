import VerifiedTalmud.Catalog
/-! 117b:4. Number the psalm portions in order and let b be the bound. Assume the conventional number 114 for that psalm. The number does not appear in the paragraph. -/
namespace Talmud.UntilExclusive
open Catalog

def words : List String := ["רבה", "בר", "רב", "הונא", "מתרץ", "לטעמיה", "דכולי", "עלמא", "הללויה", "ריש", "פירקא", "מאן", "דאמר", "עד", "אם", "הבנים", "שמחה", "שפיר", "ומאן", "דאמר", "עד", "בצאת", "ישראל", "סבר", "עד", "ולא", "עד", "בכלל"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (x b : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 24).take 4 = ["עד", "ולא", "עד", "בכלל"]) ∧
    (x < b ↔ x + 1 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x b : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 20).take 3 = ["עד", "בצאת", "ישראל"]) ∧
    (b = 114 → x < b → x ≤ 113) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UntilExclusive
