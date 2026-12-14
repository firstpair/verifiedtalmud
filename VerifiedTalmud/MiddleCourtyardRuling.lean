import VerifiedTalmud.Catalog
/-! 49b:4. The ruling follows Rabbi Shimon of the mishna: the middle courtyard with either outer one, but not the two outer ones with each other. The flags record that the middle courtyard is involved and that both courtyards are outer ones. Bare Rabba is taken as Rabba bar Naḥmani. Count Rabba, Rav Ḥama bar Gurya and Rav as one each. -/
namespace Talmud.MiddleCourtyardRuling
open Catalog

def words : List String := ["אמר", "רבה", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כרבי", "שמעון:"]

abbrev mayCarry (involvesMiddle bothOuter : Bool) := involvesMiddle && !bothOuter

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 2).take 5 = ["אמר", "רב", "חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["כרבי", "שמעון:"]) else
  false

theorem textualCase (m o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 3 = ["הלכה", "כרבי", "שמעון:"]) ∧
    (mayCarry m o = true ↔ m = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["אמר", "רבה", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MiddleCourtyardRuling
