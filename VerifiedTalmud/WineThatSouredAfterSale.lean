import VerifiedTalmud.Catalog
/-! 96a:9–10. Each flag records whether that amora says the answer followed Rabbi Yoḥanan. Rav Mari, the other disputant, is left unnamed because several bear the name. Days are counted from the sale. -/
namespace Talmud.WineThatSouredAfterSale
open Catalog

def paragraph9 : List String := ["כמאן", "פשט", "ליה", "פליגי", "בה", "רב", "מרי", "ורב", "זביד", "חד", "אמר", "כרבי", "יוחנן", "וחד", "אמר", "כרבי", "יהושע", "בן", "לוי:"]
def paragraph10 : List String := ["איתמר", "המוכר", "חבית", "יין", "לחברו", "והחמיצה", "אמר", "רב", "כל", "ג'", "ימים", "הראשונים", "ברשות", "מוכר", "מכאן", "ואילך", "ברשות", "לוקח"]

def words : List String := paragraph9 ++ paragraph10
abbrev split (firstFollowsYohanan secondFollowsYohanan : Bool) := firstFollowsYohanan != secondFollowsYohanan
abbrev sellerRisk (day : Nat) : Bool := decide (day ≤ 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 7).take 2 = ["ורב", "זביד"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["כרבי", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 15).take 3 = ["כרבי", "יהושע", "בן"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["אמר", "רב", "כל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 10 = ["חד", "אמר", "כרבי", "יוחנן", "וחד", "אמר", "כרבי", "יהושע", "בן", "לוי:"]) ∧
    (split a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 8 = ["ימים", "הראשונים", "ברשות", "מוכר", "מכאן", "ואילך", "ברשות", "לוקח"]) ∧
    (sellerRisk 3 = true ∧ sellerRisk 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineThatSouredAfterSale
