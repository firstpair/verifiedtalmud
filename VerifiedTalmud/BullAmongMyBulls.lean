import VerifiedTalmud.Catalog
/-! 108b:23–24. Rank 1 is the largest. Rav Naḥman reports Rabba bar Avuh’s distinction; with three animals “one of my bulls” would be the middle one. Rav Huna cites a ruling in Ulla’s name: a seller gives the least house, here rank 3 of 3, while a consecrator gives generously. -/
namespace Talmud.BullAmongMyBulls
open Catalog

def paragraph23 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "דאמר", "אחד", "משוורי", "הקדש", "אבל", "אמר", "שור", "בשוורי", "הקדש", "הגדול", "שבהן", "הקדש", "תורא", "בתוראי", "קאמר"]
def paragraph24 : List String := ["איני", "והאמר", "רב", "הונא", "אמר", "ר'", "חייא", "משמיה", "דעולא", "האומר", "לחבירו", "בית", "בביתי", "אני", "מוכר", "לך", "מראהו", "עלייה", "לאו", "משום", "דגריע", "לא", "מעולה", "שבבתים:"]

def words : List String := paragraph23 ++ paragraph24
abbrev rankFromTop (bullAmongMyBulls : Bool) (herd : Nat) : Nat := if bullAmongMyBulls || herd ≤ 2 then 1 else 2
abbrev saleRank (houses : Nat) : Nat := houses

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 6).take 1 = ["אבוה"]) else
  if p = «rav-huna» then decide ((words.drop 28).take 1 = ["הונא"]) else
  if p = «ulla» then decide ((words.drop 33).take 1 = ["דעולא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 22).take 3 = ["תורא", "בתוראי", "קאמר"]) ∧
    (rankFromTop true n = 1 ∧ rankFromTop false 3 = 2) := by
  refine ⟨by decide, ?_⟩
  simp [rankFromTop]

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 36).take 7 = ["בית", "בביתי", "אני", "מוכר", "לך", "מראהו", "עלייה"]) ∧
    (saleRank 3 = 3 ∧ rankFromTop true 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullAmongMyBulls
