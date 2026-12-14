import VerifiedTalmud.Catalog
/-! 9b:5–6. The flags record an extra full month in the year and that it falls in the summer, between Passover and Rosh HaShana. Full months have thirty days and deficient months twenty-nine. -/
namespace Talmud.SevenFullMonths
open Catalog

def paragraph5 : List String := ["אלא", "לרב", "הונא", "דאמר", "עבדינן", "מעוברין", "הא", "זימנין", "דמשכחת", "לאור", "אור", "עיבורו"]
def paragraph6 : List String := ["אמר", "לך", "רב", "הונא", "ולעולא", "מי", "ניחא", "שמונה", "הוא", "דלא", "עבדינן", "הא", "שבעה", "עבדינן", "שבעה", "זימנין", "דלא", "עבדינן", "בסיתוא", "ועבדינן", "בקייטא", "והא", "הוה", "לאור", "אור", "עיבורו"]

def words : List String := paragraph5 ++ paragraph6
abbrev twoDaysLate (extraFullMonth inSummer : Bool) := extraFullMonth && inSummer

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["אלא", "לרב", "הונא", "דאמר"]) else
  if p = «ulla» then decide ((words.drop 16).take 3 = ["ולעולא", "מי", "ניחא"]) else
  false

theorem textualCase (x s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 6 = ["הא", "זימנין", "דמשכחת", "לאור", "אור", "עיבורו"]) ∧
    (twoDaysLate x s = true ↔ x = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases s <;> decide

theorem consequence (full deficient : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 19).take 7 = ["שמונה", "הוא", "דלא", "עבדינן", "הא", "שבעה", "עבדינן"]) ∧
    (full = 7 → deficient = 12 - full → 30 * full + 29 * deficient = 355) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenFullMonths
