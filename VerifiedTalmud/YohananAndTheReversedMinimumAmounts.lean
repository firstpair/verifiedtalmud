import VerifiedTalmud.Catalog
/-! 59b:22–23. For positive quantities, the distinction between the oil and frankincense reports matters exactly when the addition and the meal lie on opposite sides of the olive-sized threshold. For a positive threshold, simultaneous satisfaction of the two numerical tests requires a total of at least two threshold units. At equality the split is uniquely determined. -/
namespace Talmud.YohananAndTheReversedMinimumAmounts
open Catalog

def paragraph22 : List String := ["אמר", "רב", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "נתן", "משהו", "שמן", "על", "גבי", "כזית", "מנחה", "פסל", "מאי", "טעמא", "לא", "ישים", "שימה", "כל", "דהו", "עליה", "עד", "דאיכא", "שיעורא"]
def paragraph23 : List String := ["ואמר", "רב", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "נתן", "כזית", "לבונה", "על", "גבי", "משהו", "מנחה", "פסל", "מאי", "טעמא", "לא", "יתן", "כתיב", "עד", "דאיכא", "נתינה", "עליה"]

def words : List String := paragraph22 ++ paragraph23
def oil (addition meal minimum : Nat) := 0 < addition ∧ minimum ≤ meal
def incense (addition meal minimum : Nat) := minimum ≤ addition ∧ 0 < meal

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a m u : Nat) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 6 = ["משהו", "שמן", "על", "גבי", "כזית", "מנחה"] ∧
     (words.drop 36).take 6 = ["כזית", "לבונה", "על", "גבי", "משהו", "מנחה"]) ∧
    (0 < a → 0 < m → (¬ (oil a m u ↔ incense a m u) ↔ a < u ∧ u ≤ m ∨ m < u ∧ u ≤ a)) := by
  refine ⟨by decide, ?_⟩
  unfold oil incense
  omega

theorem consequence (a m u : Nat) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 7 = ["שימה", "כל", "דהו", "עליה", "עד", "דאיכא", "שיעורא"] ∧
     (words.drop 45).take 6 = ["לא", "יתן", "כתיב", "עד", "דאיכא", "נתינה"]) ∧
    (0 < u → oil a m u → incense a m u → 2*u ≤ a+m ∧ (a+m = 2*u ↔ a = u ∧ m = u)) := by
  refine ⟨by decide, ?_⟩
  unfold oil incense
  omega

end Talmud.YohananAndTheReversedMinimumAmounts
