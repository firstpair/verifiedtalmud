import VerifiedTalmud.Catalog
/-! 40a:2–3. The number codes the reading: 1 a claim for coins worth a dinar, 2 a claim of value. On Rabbi Elazar’s reading the claim was for coins, and a peruta counts as a coin, so admitting to it makes him liable. For Rav the claim was for value, and the words mean that all fall under the one law of coinage. -/
namespace Talmud.ClaimOfADinarOfCoins
open Catalog

def paragraph2 : List String := ["אמר", "רבי", "אלעזר", "בשטענו", "בדינר", "מטבעות", "וקא", "משמע", "לן", "דפרוטה", "בכלל", "מטבע", "איתא", "דיקא", "נמי", "דקתני", "שהכל", "מין", "מטבע", "אחת"]
def paragraph3 : List String := ["ורב", "שהכל", "דין", "מטבע", "אחת"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (claimedCoins admittedCoin : Bool) : Bool := claimedCoins && admittedCoin
abbrev readingOf (sage : Person) : Nat := if sage = «rabbi-elazar-b-pedat» then 1 else if sage = «rav» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 20).take 1 = ["ורב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["דפרוטה", "בכלל", "מטבע", "איתא"]) ∧
    (readingOf «rabbi-elazar-b-pedat» = 1 ∧ liable true true = true ∧ liable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["ורב", "שהכל", "דין", "מטבע", "אחת"]) ∧
    (readingOf «rav» = 2 ∧ readingOf «rabbi-elazar-b-pedat» ≠ readingOf «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClaimOfADinarOfCoins
