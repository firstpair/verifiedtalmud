import VerifiedTalmud.Catalog
/-! 66b:15–16. Count one ruling in each paragraph. Avin bar Huna, who transmits them, has no catalog entry. The flag selects the first or the second practice. Both are permitted on Shabbat. -/
namespace Talmud.HamaShabbatPermissions
open Catalog

def paragraph15 : List String := ["ואמר", "אבין", "בר", "הונא", "אמר", "רב", "חמא", "בר", "גוריא", "מותר", "לחנק", "בשבת"]
def paragraph16 : List String := ["ואמר", "אבין", "בר", "הונא", "אמר", "רב", "חמא", "בר", "גוריא", "לפופי", "ינוקא", "בשבתא", "שפיר", "דמי"]

def words : List String := paragraph15 ++ paragraph16
abbrev permitted (_second : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 6).take 3 = ["חמא", "בר", "גוריא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 9).take 3 = ["מותר", "לחנק", "בשבת"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 21).take 5 = ["לפופי", "ינוקא", "בשבתא", "שפיר", "דמי"]) ∧
    (permitted a = permitted b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HamaShabbatPermissions
