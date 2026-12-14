import VerifiedTalmud.Catalog
/-! 49b:11–12. Thirty for a slave, fifty for the rapist or seducer and one hundred for the defamer. Code the maneh of Tyre as zero and the Arabian dinar as one. Rabbi Ḥanina, who gives a third explanation, is not modeled because the name is shared. -/
namespace Talmud.TyrianManehAndCoins
open Catalog

def paragraph11 : List String := ["שלשים", "של", "עבד", "חמשים", "של", "אונס", "ושל", "מפתה", "ומאה", "של", "מוציא", "שם", "רע", "כולם", "בשקל", "הקדש", "במנה", "צורי", "וכולן", "נפדין", "בכסף", "ובשוה", "כסף", "חוץ", "משקלים:"]
def paragraph12 : List String := ["גמ׳", "מנה", "צורי", "אמר", "רבי", "אסי", "מנה", "של", "צורי", "רבי", "אמי", "אמר", "דינרא", "ערבא", "רבי", "חנינא", "אומר", "איסתרא", "סרסיא", "דמיזדבנא", "תמניא", "בדינרא", "חמש", "מינייהו", "לפדיון", "הבן"]

def words : List String := paragraph11 ++ paragraph12
abbrev coin (p : Person) : Option Nat := if p = «rabbi-assi» then some 0 else if p = «rabbi-ammi» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 30).take 1 = ["אסי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 35).take 1 = ["אמי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 6 = ["שלשים", "של", "עבד", "חמשים", "של", "אונס"]) ∧
    (a = 30 → b = 50 → c = 100 → a + b + c = 180) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 29).take 10 = ["רבי", "אסי", "מנה", "של", "צורי", "רבי", "אמי", "אמר", "דינרא", "ערבא"]) ∧
    (coin «rabbi-assi» = some 0 ∧ coin «rabbi-ammi» = some 1 ∧ coin «rabbi-assi» ≠ coin «rabbi-ammi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TyrianManehAndCoins
