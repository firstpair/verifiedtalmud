import VerifiedTalmud.Catalog
/-! 22a:1. The proposed transition needs three verses in the new paragraph and at least three left for the next reader. Two verses from the previous paragraph add to the reader’s total but leave the final paragraph with only two after three are taken. -/
namespace Talmud.FiveVersesCannotSupportTwoThrees
open Catalog

def words : List String := ["אין", "מתחילין", "בפרשה", "פחות", "משלשה", "פסוקים", "ליקרי", "תרי", "מהא", "ותלתא", "מהך", "פשו", "להו", "תרי"]

abbrev split699 (read remaining : Nat) := read + remaining = 5 ∧ 3 ≤ read ∧ 3 ≤ remaining

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 6 = ["אין", "מתחילין", "בפרשה", "פחות", "משלשה", "פסוקים"]) ∧
    (¬ split699 a b) := by
  refine ⟨by decide, ?_⟩
  unfold split699
  omega

theorem consequence  :
    ((words.drop 6).take 8 = ["ליקרי", "תרי", "מהא", "ותלתא", "מהך", "פשו", "להו", "תרי"]) ∧
    (2+3 = 5 ∧ 5-3 = 2 ∧ ¬ split699 3 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveVersesCannotSupportTwoThrees
