import VerifiedTalmud.Catalog
/-! 3a:9–11. The first flag says the payment is half damage, the second that half damage is classed as a fine. For the view that it is a fine, the mishna lists money cases and then a fine. Double payment and fourfold or fivefold payment for a thief: each multiplies the principal. The model computes only the multiples. -/
namespace Talmud.HalfDamageAsAFine
open Catalog

def paragraph9 : List String := ["חצי", "נזק", "נמי", "היינו", "חבלות", "תנא", "ממונא", "וקתני", "קנסא"]
def paragraph10 : List String := ["הניחא", "למאן", "דאמר", "פלגא", "ניזקא", "קנסא", "אלא", "למאן", "דאמר", "פלגא", "ניזקא", "ממונא", "מאי", "איכא", "למימר"]
def paragraph11 : List String := ["אלא", "איידי", "דקא", "בעי", "למיתנא", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "דממון"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev isFine (halfDamage halfDamageIsFine : Bool) : Bool := halfDamage && halfDamageIsFine
abbrev multiplePayment (principal factor : Nat) : Nat := principal * factor

theorem textualCase (h : Bool) :
    ((words.drop 5).take 4 = ["תנא", "ממונא", "וקתני", "קנסא"]) ∧
    (isFine true true = true ∧ isFine h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Nat) :
    ((words.drop 29).take 5 = ["תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה"]) ∧
    (multiplePayment p 2 = 2 * p ∧ multiplePayment 1 4 = 4 ∧ multiplePayment 1 5 = 5) := by
  refine ⟨by decide, ?_⟩
  unfold multiplePayment
  omega

end Talmud.HalfDamageAsAFine
