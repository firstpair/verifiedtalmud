import VerifiedTalmud.Catalog
/-! 100a:1–5. Restrict attention to distinct entities and portions important enough for guests. Each supplies an independent reason. Give the nerve only the first feature and the serving only the second. Compare the full rule with dropping each ground. -/
namespace Talmud.TwoReasonsToResistNullification
open Catalog

def paragraph1 : List String := ["בריה", "שאני:"]
def paragraph2 : List String := ["וכן", "חתיכה", "של", "נבלה", "[וכו']:", "ותבטיל", "ברובא"]
def paragraph3 : List String := ["הניחא", "למאן", "דאמר", "כל", "שדרכו", "לימנות", "שנינו", "אלא", "למ\"ד", "את", "שדרכו", "לימנות", "שנינו", "מאי", "איכא", "למימר", "שאני", "חתיכה", "הואיל", "וראויה", "להתכבד", "בה", "לפני", "האורחים"]
def paragraph4 : List String := ["וצריכא", "דאי", "אשמעינן", "גיד", "משום", "דבריה", "היא", "אבל", "חתיכה", "אימא", "לא"]
def paragraph5 : List String := ["ואי", "אשמעינן", "חתיכה", "הואיל", "וראויה", "להתכבד", "בה", "לפני", "האורחים", "אבל", "גיד", "אימא", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev protectedItem (whole guestPortion : Bool) := whole || guestPortion

theorem textualCase (b : Bool) :
    ((words.drop 0).take 2 = ["בריה", "שאני:"] ∧
     (words.drop 25).take 8 = ["שאני", "חתיכה", "הואיל", "וראויה", "להתכבד", "בה", "לפני", "האורחים"]) ∧
    (protectedItem true b = true ∧ protectedItem b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 34).take 10 = ["דאי", "אשמעינן", "גיד", "משום", "דבריה", "היא", "אבל", "חתיכה", "אימא", "לא"] ∧
     (words.drop 44).take 14 = ["ואי", "אשמעינן", "חתיכה", "הואיל", "וראויה", "להתכבד", "בה", "לפני", "האורחים", "אבל", "גיד", "אימא", "לא", "צריכא"]) ∧
    (protectedItem true false ≠ protectedItem false false ∧ protectedItem false true ≠ protectedItem false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReasonsToResistNullification
