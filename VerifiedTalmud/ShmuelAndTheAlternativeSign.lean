import VerifiedTalmud.Catalog
/-! 64b:10. Model the signs in the report of Rav Yehuda in the name of Rav and in Shmuel’s reply by independent endpoints. If the first lasts longer, the intervening interval is exactly where only it holds. Under this interval model the two tests agree every day exactly if their endpoints agree. No physiological equivalence is assumed. -/
namespace Talmud.ShmuelAndTheAlternativeSign
open Catalog

def words : List String := ["עד", "שתחיה", "המכה", "עד", "כמה", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "זמן", "שנוחרת", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "נחירה", "זו", "איני", "יודע", "מה", "היא", "אלא", "כל", "זמן", "שהרוק", "מצוי", "בתוך", "הפה", "מחמת", "תשמיש"]

def during (day cutoff : Nat) := day < cutoff

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["דשמואל"]) else
  false

theorem textualCase (d a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 3 = ["כל", "זמן", "שנוחרת"] ∧
     (words.drop 25).take 9 = ["אלא", "כל", "זמן", "שהרוק", "מצוי", "בתוך", "הפה", "מחמת", "תשמיש"]) ∧
    ((during d a ∧ ¬ during d b) ↔ b ≤ d ∧ d < a) := by
  refine ⟨by decide, ?_⟩
  unfold during
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 6 = ["נחירה", "זו", "איני", "יודע", "מה", "היא"]) ∧
    ((∀ d, during d a ↔ during d b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold during
  constructor
  · intro h
    have ha := h a
    have hb := h b
    omega
  · intro h
    subst b
    simp

end Talmud.ShmuelAndTheAlternativeSign
