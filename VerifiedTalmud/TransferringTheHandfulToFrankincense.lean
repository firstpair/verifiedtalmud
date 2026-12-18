import VerifiedTalmud.Catalog
/-! 106b:19. Take h units to be one full handful. The juxtaposition supplies the same minimum for frankincense without fixing its absolute volume. Work in a common discrete unit with a positive handful and additive amounts. This is a minimum and places no upper bound on the gift. -/
namespace Talmud.TransferringTheHandfulToFrankincense
open Catalog

def words : List String := ["לבונה", "לא", "יפחות", "מן", "הקומץ:", "מנלן", "דכתיב", "(ויקרא", "ו,", "ח)", "והרים", "ממנו", "בקומצו", "מסלת", "המנחה", "ומשמנה", "ואת", "כל", "הלבונה", "מקיש", "לבונה", "להרמה", "דמנחה", "מה", "הרמה", "דמנחה", "קומץ", "אף", "לבונה", "נמי", "קומץ:"]

abbrev enough1528 (measure amount : Nat) := 0 < measure ∧ measure ≤ amount

theorem textualCase (h : Nat) :
    ((words.drop 19).take 4 = ["מקיש", "לבונה", "להרמה", "דמנחה"] ∧
     (words.drop 23).take 8 = ["מה", "הרמה", "דמנחה", "קומץ", "אף", "לבונה", "נמי", "קומץ:"]) ∧
    (0 < h → enough1528 h h ∧ ¬ enough1528 h (h - 1)) := by
  refine ⟨by decide, ?_⟩
  unfold enough1528; omega

theorem consequence (h a b : Nat) :
    ((words.drop 0).take 5 = ["לבונה", "לא", "יפחות", "מן", "הקומץ:"] ∧
     (words.drop 27).take 4 = ["אף", "לבונה", "נמי", "קומץ:"]) ∧
    (0 < h → (enough1528 h (a + b) ↔ h - a ≤ b)) := by
  refine ⟨by decide, ?_⟩
  unfold enough1528; omega

end Talmud.TransferringTheHandfulToFrankincense
