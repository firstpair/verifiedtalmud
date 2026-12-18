import VerifiedTalmud.Catalog
/-! 22b:2. Model the question about Ezra’s ordinance. If the original rule covers a case, both faithful reports must agree with the prescribed requirement for it. The later distinction between covered and additional cases motivates testing the limit of this method. Use natural numbers as labels for requirements. -/
namespace Talmud.WhatTheInquiryIntoEzrasOrdinanceCanSettle
open Catalog

def words : List String := ["מכדי", "כולהו", "אמוראי", "ותנאי", "בדעזרא", "קמיפלגי", "ונחזי", "עזרא", "היכי", "תקן"]

abbrev constrained1562 (covered : Prop) (baseline proposal : Nat) := covered → proposal = baseline

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 7).take 1 = ["עזרא"]) else
  false

theorem textualCase (c : Prop) (n a b : Nat) :
    (inPassage «ezra» = true ∧
     (words.drop 4).take 6 = ["בדעזרא", "קמיפלגי", "ונחזי", "עזרא", "היכי", "תקן"]) ∧
    (c → constrained1562 c n a → constrained1562 c n b → a = b) := by
  refine ⟨by decide, ?_⟩
  intro hc ha hb
  exact (ha hc).trans (hb hc).symm

theorem consequence (c : Prop) (n a b : Nat) :
    (inPassage «ezra» = true ∧
     (words.drop 6).take 4 = ["ונחזי", "עזרא", "היכי", "תקן"]) ∧
    (a ≠ b → constrained1562 c n a → constrained1562 c n b → ¬ c) := by
  refine ⟨by decide, ?_⟩
  intro h ha hb hc
  exact h ((ha hc).trans (hb hc).symm)

end Talmud.WhatTheInquiryIntoEzrasOrdinanceCanSettle
