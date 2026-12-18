import VerifiedTalmud.Catalog
/-! 84a:3–4. Compare the proposed weak inference from the mishna with Rav Ḥisda’s rule in the overcharged buyer case. Only allowing both parties to withdraw separates the tests. In the proposed explanation ordinary bargaining talk might leave neither party a remedy. Affirming the buyer’s right excludes that possibility without itself excluding a mutual remedy. -/
namespace Talmud.WhatHisdaAddsToTheWheatCase
open Catalog

def paragraph3 : List String := ["מאי", "קא", "משמע", "לן", "מתני׳", "היא", "אי", "ממתני'", "הוה", "אמינא", "דלמא", "דרב", "חסדא", "תרוייהו", "מצו", "הדרי", "בהו", "ומתני'", "הא", "אתא", "לאשמועינן", "דלוקח", "יכול", "לחזור", "בו"]
def paragraph4 : List String := ["דס\"ד", "אמינא", "משום", "דכתיב", "(משלי", "כ,", "יד)", "רע", "רע", "יאמר", "הקונה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev inferred1430 (buyer _seller : Bool) := buyer
abbrev hisda1430 (buyer seller : Bool) := buyer && !seller

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 7 = ["דלמא", "דרב", "חסדא", "תרוייהו", "מצו", "הדרי", "בהו"] ∧
     (words.drop 21).take 4 = ["דלוקח", "יכול", "לחזור", "בו"]) ∧
    (inferred1430 b s ≠ hisda1430 b s ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 32).take 4 = ["רע", "רע", "יאמר", "הקונה:"]) ∧
    (inferred1430 false false = false ∧ inferred1430 true false = true ∧ inferred1430 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatHisdaAddsToTheWheatCase
