import VerifiedTalmud.Catalog
/-! 79b:6–8. Count days of personal food on a positive-length trip under the reported allocation. Assume purchase is possible only with effort at successive stations. The driver resupplies and the renter need not. -/
namespace Talmud.PappasStationByStationProvisions
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "השוכר", "את", "החמור", "לרכוב", "עליה", "שוכר", "מניח", "עליה", "כסותו", "ולגנותו", "ומזונות", "של", "אותה", "הדרך", "מכאן", "ואילך", "חמר", "מעכב", "עליו", "חמר", "מניח", "עליו", "שעורים", "ותבן", "ומזונותיו", "של", "אותו", "היום", "מכאן", "ואילך", "שוכר", "מעכב", "עליו"]
def paragraph7 : List String := ["היכי", "דמי", "אי", "דשכיח", "למזבן", "חמר", "נמי", "ליעכב", "ואי", "דלא", "שכיח", "למזבן", "שוכר", "נמי", "לא", "ליעכב"]
def paragraph8 : List String := ["אמר", "רב", "פפא", "לא", "צריכא", "דשכיח", "למטרח", "ולמזבן", "מאוונא", "לאוונא", "חמר", "דרכיה", "למטרח", "ולמזבן", "שוכר", "לאו", "דרכיה", "למטרח", "ולמזבן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev allowance (days : Nat) (resupplies : Bool) := if resupplies then 1 else days

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 52).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 4 = ["ומזונות", "של", "אותה", "הדרך"] ∧
     (words.drop 26).take 4 = ["ומזונותיו", "של", "אותו", "היום"]) ∧
    (0 < d → allowance d false = allowance d true + (d - 1)) := by
  refine ⟨by decide, ?_⟩
  simp [allowance] <;> omega

theorem consequence (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 51).take 10 = ["אמר", "רב", "פפא", "לא", "צריכא", "דשכיח", "למטרח", "ולמזבן", "מאוונא", "לאוונא"] ∧
     (words.drop 61).take 9 = ["חמר", "דרכיה", "למטרח", "ולמזבן", "שוכר", "לאו", "דרכיה", "למטרח", "ולמזבן"]) ∧
    (0 < d → (allowance d false ≠ allowance d true ↔ 2 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [allowance] <;> omega

end Talmud.PappasStationByStationProvisions
