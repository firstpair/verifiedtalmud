import VerifiedTalmud.Catalog
/-! 15b:6–9. No: double payment of 200 for damage of 100 is not paid by admission. The halakha is that half damage is a fine, and a fine is not paid by admission: 50 for 100 is not paid. -/
namespace Talmud.HalfDamageIsAFine
open Catalog

def paragraph6 : List String := ["תא", "שמע", "זה", "הכלל", "כל", "המשלם", "יותר", "על", "מה", "שהזיק", "אינו", "משלם", "על", "פי", "עצמו", "מאי", "לאו", "הא", "פחות", "ממה", "שהזיק", "משלם"]
def paragraph7 : List String := ["לא", "הא", "כמה", "שהזיק", "משלם"]
def paragraph8 : List String := ["אבל", "פחות", "מאי", "הכי", "נמי", "דלא", "משלם", "אי", "הכי", "אדתני", "זה", "הכלל", "כל", "המשלם", "יותר", "על", "מה", "שהזיק", "אינו", "משלם", "על", "פי", "עצמו", "ליתני", "זה", "הכלל", "כל", "שאינו", "משלם", "כמה", "שהזיק", "דמשמע", "פחות", "ומשמע", "יותר", "תיובתא"]
def paragraph9 : List String := ["והלכתא", "פלגא", "נזקא", "קנסא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev paysOnAdmission (fine : Bool) (owes damage : Nat) : Bool := !fine && decide (owes ≤ damage)

theorem textualCase  :
    ((words.drop 4).take 11 = ["כל", "המשלם", "יותר", "על", "מה", "שהזיק", "אינו", "משלם", "על", "פי", "עצמו"]) ∧
    (paysOnAdmission false 200 100 = false ∧ paysOnAdmission false 100 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 63).take 4 = ["והלכתא", "פלגא", "נזקא", "קנסא"]) ∧
    (paysOnAdmission true 50 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfDamageIsAFine
