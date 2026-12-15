import VerifiedTalmud.Catalog
/-! 9a:1–2. Require something left to bring on a later festival day. Assume the only interruption in view is the day ending before the remaining offerings could be brought. -/
namespace Talmud.WhatFinishedOnTheFestival
open Catalog

def paragraph1 : List String := ["לא", "שנו", "אלא", "שלא", "גמר", "אבל", "גמר", "חוזר", "ומקריב"]
def paragraph2 : List String := ["מאי", "גמר", "אילימא", "גמר", "קרבנותיו", "מאי", "מקריב", "אלא", "שלא", "גמר", "היום", "אבל", "גמר", "היום", "חוזר", "ומקריב:"]

def words : List String := paragraph1 ++ paragraph2
abbrev resumeLater (ended : Bool) (remaining : Nat) := ended = true ∧ 0 < remaining

theorem textualCase (ended : Bool) :
    ((words.drop 9).take 7 = ["מאי", "גמר", "אילימא", "גמר", "קרבנותיו", "מאי", "מקריב"]) ∧
    (¬ resumeLater ended 0) := by
  refine ⟨by decide, ?_⟩
  simp [resumeLater]

theorem consequence (n : Nat) :
    ((words.drop 16).take 9 = ["אלא", "שלא", "גמר", "היום", "אבל", "גמר", "היום", "חוזר", "ומקריב:"]) ∧
    ((resumeLater true n ∧ ¬ resumeLater false n) ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [resumeLater]

end Talmud.WhatFinishedOnTheFestival
