import VerifiedTalmud.Catalog
/-! 88b:1. Not washed. No poverty where wealth. -/
namespace Talmud.NoPovertyInWealth
open Catalog

def words : List String := ["הוגעו", "לנתר", "ואהל", "אף", "במים", "אין", "מכבסים", "ויש", "אומרים", "אין", "מכבסין", "אותן", "כל", "עיקר", "שאין", "עניות", "במקום", "עשירות:"]

abbrev water4710 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 4 = ["אף", "במים", "אין", "מכבסים"]) ∧
    (water4710 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["שאין", "עניות", "במקום", "עשירות:"]) ∧
    (water4710 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoPovertyInWealth
