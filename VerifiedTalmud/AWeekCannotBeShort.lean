import VerifiedTalmud.Catalog
/-! 6b:10. Use Rabbi Yonatan’s criterion as a test for a shorter form of the same unit. With the week invariably seven days, no pair of its permitted lengths passes. Compare Rabbi Yonatan’s wording with Rabbi Yoshiya’s argument from hair growth under the suggested agreement on thirty. Only the former is modeled by variable calendar length. -/
namespace Talmud.AWeekCannotBeShort
open Catalog

def words : List String := ["אמר", "מר", "אי", "אלו", "הן", "ימים", "שצריכין", "למלאות", "הוי", "אומר", "שלשים", "ואימא", "שבת", "שבת", "מי", "איכא", "חסירותא"]
def context6bp7 : List String := ["רבי", "יונתן", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "עד", "מלאת", "הימים", "אי", "אלו", "הן", "ימים", "שצריכין", "למלאות", "הוי", "אומר", "שלשים"]
def context6bp6 : List String := ["שומעני", "מיעוט", "ימים", "שנים", "ת\"ל", "קדוש", "יהיה", "גדל", "פרע", "אין", "גידול", "שער", "פחות", "משלשים", "דברי", "רבי", "יאשיה"]
def context6bp9 : List String := ["אמר", "לך", "רב", "מתנא", "כולי", "עלמא", "שלשים", "בעינן", "והכא", "בעד", "ועד", "בכלל", "פליגי", "רבי", "יאשיה", "סבר", "עד", "ולא", "עד", "בכלל", "ורבי", "יונתן", "סבר", "עד", "ועד", "בכלל"]


def hasShortForm (short full : Nat) := short < full

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((context6bp7.drop 0).take 3 = ["רבי", "יונתן", "אומר"]) else
  if p = «rabbi-yoshiah» then decide ((context6bp6.drop 14).take 3 = ["דברי", "רבי", "יאשיה"]) else
  false

theorem week (x y : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 11).take 6 = ["ואימא", "שבת", "שבת", "מי", "איכא", "חסירותא"]) ∧
    (x = 7 → y = 7 → ¬hasShortForm x y) := by
  refine ⟨by decide, ?_⟩
  unfold hasShortForm
  omega

theorem month (x y : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (context6bp9.drop 4).take 4 = ["כולי", "עלמא", "שלשים", "בעינן"] ∧
     (words.drop 2).take 9 = ["אי", "אלו", "הן", "ימים", "שצריכין", "למלאות", "הוי", "אומר", "שלשים"]) ∧
    (29 ≤ x → y ≤ 30 → (hasShortForm x y ↔ x = 29 ∧ y = 30)) := by
  refine ⟨by decide, ?_⟩
  unfold hasShortForm
  omega

end Talmud.AWeekCannotBeShort
