import VerifiedTalmud.Catalog
/-! 75a:1. Count those present for the oath. The threshold alone is modeled. -/
namespace Talmud.PublicOathNumbers
open Catalog

def words : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "שלשה", "ימים", "שנים", "רבים", "שלשה", "ר'", "יצחק", "אמר", "עשרה", "עדה", "כתיב", "בהו"]

def required (p : Person) := if p = «rav-nahman-b-yitzhak» then 3 else if p = «rabbi-yitzhak» then 10 else 0
def publicFor (p : Person) (n : Nat) := required p ≤ n
theorem readings : words[5]? = some "שלשה" ∧ words[13]? = some "עשרה" ∧
    required «rav-nahman-b-yitzhak» = 3 ∧ required «rabbi-yitzhak» = 10 := by decide
theorem disputed (n : Nat) :
    (publicFor «rav-nahman-b-yitzhak» n ∧ ¬ publicFor «rabbi-yitzhak» n) ↔ 3 ≤ n ∧ n ≤ 9 := by
  have h : «rabbi-yitzhak» ≠ «rav-nahman-b-yitzhak» := by decide
  simp [publicFor,required,h] <;> omega
theorem margin (n : Nat) : publicFor «rav-nahman-b-yitzhak» n ↔ publicFor «rabbi-yitzhak» (n+7) := by
  have h : «rabbi-yitzhak» ≠ «rav-nahman-b-yitzhak» := by decide
  simp [publicFor,required,h] <;> omega

end Talmud.PublicOathNumbers
