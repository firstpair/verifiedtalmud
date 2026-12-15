import VerifiedTalmud.Catalog
/-! 20b:14. Represent the sela and shekel by ordered price bounds, without assuming a currency conversion. Distinguish numerical feasibility from the Mishnah’s classification as exhortation. Use the minimum as a witness when possible. -/
namespace Talmud.BargainingVowsAndOpposedPriceLimits
open Catalog

def words : List String := ["מתני׳", "ארבעה", "נדרים", "התירו", "חכמים", "נדרי", "זרוזין", "ונדרי", "הבאי", "ונדרי", "שגגות", "ונדרי", "אונסין", "נדרי", "זרוזין", "כיצד", "היה", "מוכר", "חפץ", "ואמר", "קונם", "שאיני", "פוחת", "לך", "מן", "הסלע", "והלה", "אומר", "קונם", "שאיני", "מוסיף", "לך", "על", "השקל"]

abbrev literalDeal (floor ceiling price : Nat) := floor ≤ price ∧ price ≤ ceiling

theorem textualCase (low high p : Nat) :
    ((words.drop 20).take 6 = ["קונם", "שאיני", "פוחת", "לך", "מן", "הסלע"] ∧
     (words.drop 28).take 6 = ["קונם", "שאיני", "מוסיף", "לך", "על", "השקל"]) ∧
    (low < high → ¬ literalDeal high low p) := by
  refine ⟨by decide, ?_⟩
  unfold literalDeal
  omega

theorem consequence (a b : Nat) :
    ((words.drop 13).take 6 = ["נדרי", "זרוזין", "כיצד", "היה", "מוכר", "חפץ"] ∧
     (words.drop 26).take 8 = ["והלה", "אומר", "קונם", "שאיני", "מוסיף", "לך", "על", "השקל"]) ∧
    ((∃ p, literalDeal a b p) ↔ a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold literalDeal
  constructor
  · rintro ⟨p, h, k⟩
    exact Nat.le_trans h k
  · intro h
    exact ⟨a, Nat.le_refl a, h⟩

end Talmud.BargainingVowsAndOpposedPriceLimits
