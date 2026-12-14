import VerifiedTalmud.Catalog
/-! 53a:13–16. The Tent of Meeting in the wilderness, Shiloh and the eternal Temple. Punishment requires both a warning and a stated penalty. -/
namespace Talmud.SmokeRaiserVerses
open Catalog

def paragraph13 : List String := ["רב", "ששת", "אמר", "אין", "לי", "אלא", "אהל", "מועד", "שבמדבר", "שילה", "ובית", "עולמים", "מניין", "ת\"ל", "וכסה"]
def paragraph14 : List String := ["האי", "(ויקרא", "טז,", "טז)", "מוכן", "יעשה", "לאהל", "מועד", "השוכן", "אתם", "נפקא"]
def paragraph15 : List String := ["אלא", "הכי", "קאמר", "אין", "לי", "אלא", "ביום", "הכפורים", "בשאר", "ימות", "השנה", "מניין", "ת\"ל", "וכסה"]
def paragraph16 : List String := ["רב", "אשי", "אמר", "חד", "למצוה", "וחד", "לעכב", "רבא", "אמר", "חד", "לעונש", "וחד", "לאזהרה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev deathPenalty (warned punishmentStated : Bool) := warned && punishmentStated

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["רב", "ששת"]) else
  if p = «rav-ashi» then decide ((words.drop 40).take 2 = ["רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 47).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (tent shiloh temple : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["אהל", "מועד", "שבמדבר", "שילה", "ובית", "עולמים"]) ∧
    (tent = 1 → shiloh = 1 → temple = 1 → tent + shiloh + temple = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 4 = ["חד", "לעונש", "וחד", "לאזהרה"]) ∧
    (deathPenalty w p = true ↔ w = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

end Talmud.SmokeRaiserVerses
