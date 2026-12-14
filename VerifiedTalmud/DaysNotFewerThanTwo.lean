import VerifiedTalmud.Catalog
/-! 5a:3–5. The saying sets two as the minimum. The first flag, false here, records that the nazirite verse mentions no years; the source must match it. -/
namespace Talmud.DaysNotFewerThanTwo
open Catalog

def paragraph3 : List String := ["מאי", "טעמא", "דרבי", "יליף", "מבתי", "ערי", "חומה", "והא", "רבי", "הוא", "דאמר", "אין", "ימים", "פחותין", "משנים"]
def paragraph4 : List String := ["האי", "גזירה", "שוה", "משום", "כובד", "גמיר", "ובשני", "ימים", "ליכא", "כובד"]
def paragraph5 : List String := ["ואימא", "ב'", "שנים", "דכתיב", "ויהי", "מקץ", "שנתים", "ימים", "דנין", "ימים", "שאין", "עמהן", "שנים", "מימים", "שאין", "עמהן", "שנים", "ואל", "יוכיח", "זה", "שיש", "עמו", "שנים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev comparable (yearsHere yearsThere : Bool) := yearsHere == yearsThere

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 4 = ["מאי", "טעמא", "דרבי", "יליף"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 4 = ["אין", "ימים", "פחותין", "משנים"]) ∧
    (d ≥ 2 → 1 < d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 9 = ["דנין", "ימים", "שאין", "עמהן", "שנים", "מימים", "שאין", "עמהן", "שנים"]) ∧
    (comparable false t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DaysNotFewerThanTwo
