import VerifiedTalmud.Catalog
/-! 18a:1–2. Use the first opinion and the two-hundredfold ratio in the aligned explanation, with two equal positive quantities. Switch to consumption under Rabbi Shimon. Measure in arbitrary discrete units and test positivity alone. -/
namespace Talmud.OrlaAndVineyardQuantities
open Catalog

def paragraph1 : List String := ["מתני׳", "הערלה", "וכלאי", "הכרם", "מצטרפין", "זה", "עם", "זה", "רבי", "שמעון", "אומר", "אין", "מצטרפין"]
def paragraph2 : List String := ["גמ׳", "ומי", "צריך", "ר'", "שמעון", "לצרופי", "והתניא", "ר\"ש", "אומר", "כל", "שהוא", "למכות", "תני", "אין", "צריכין", "לצרף"]

def words : List String := paragraph1 ++ paragraph2
abbrev mixtureProhibited (a b permitted : Nat) := permitted < 200 * (a+b)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 7 = ["הערלה", "וכלאי", "הכרם", "מצטרפין", "זה", "עם", "זה"]) ∧
    (0 < n → mixtureProhibited n n (200*n) ∧ ¬ mixtureProhibited n 0 (200*n)) := by
  refine ⟨by decide, ?_⟩
  unfold mixtureProhibited; omega

theorem consequence (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 7 = ["כל", "שהוא", "למכות", "תני", "אין", "צריכין", "לצרף"]) ∧
    (0 < a+b ↔ 0 < a ∨ 0 < b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OrlaAndVineyardQuantities
