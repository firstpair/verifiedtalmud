import VerifiedTalmud.Catalog
/-! 70a:24–26. They come in four pairs (travel and intercourse, wealth and work, wine and sleep, hot water and bloodletting), eight items in all. b is a base effect. Just as bloodletting below harms twofold, bloodletting above benefits twofold; both are twice the base. -/
namespace Talmud.EightHarmfulInExcessAndBloodlettingAbove
open Catalog

def paragraph24 : List String := ["שמונה", "רובן", "קשה", "ומיעוטן", "יפה", "ואלו", "הן", "דרך", "ודרך", "ארץ", "עושר", "ומלאכה", "יין", "ושינה", "חמין", "והקזת", "דם"]
def paragraph25 : List String := ["שמונה", "ממעטים", "את", "הזרע", "ואלו", "הן", "המלח", "והרעב", "והנתק", "בכייה", "ושינה", "על", "גבי", "קרקע", "וגדגדניות", "וכשות", "שלא", "בזמנה", "והקזת", "דם", "למטה", "כפלים"]
def paragraph26 : List String := ["תנא", "כשם", "שקשה", "למטה", "כפלים", "כך", "יפה", "למעלה", "כפלים", "אמר", "רב", "פפא"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev pairsListed : Nat := 4
abbrev items : Nat := 2 * pairsListed
abbrev harmBelow (b : Nat) : Nat := 2 * b
abbrev benefitAbove (b : Nat) : Nat := 2 * b

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 49).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["שמונה", "רובן", "קשה", "ומיעוטן", "יפה"]) ∧
    (items = 8 ∧ (k < items → k ≤ 7)) := by
  refine ⟨by decide, ?_⟩
  unfold items pairsListed
  omega

theorem consequence (b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 44).take 4 = ["כך", "יפה", "למעלה", "כפלים"]) ∧
    (harmBelow b = benefitAbove b ∧ harmBelow b ≥ b) := by
  refine ⟨by decide, ?_⟩
  unfold harmBelow benefitAbove
  omega

end Talmud.EightHarmfulInExcessAndBloodlettingAbove
