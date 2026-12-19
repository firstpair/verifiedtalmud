import VerifiedTalmud.Catalog
/-! 24b:6. No misuse. Peace offerings. -/
namespace Talmud.MoneyForNaziriteAfterDeath
open Catalog

def words : List String := ["שלאחר", "מיתה", "מנלן", "דתניא", "המפריש", "מעות", "לנזירותו", "לא", "נהנין", "ולא", "מועלין", "בהן", "מפני", "שהן", "ראויין", "להביא", "בכולן", "שלמים"]

abbrev misuse5537 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 8 = ["המפריש", "מעות", "לנזירותו", "לא", "נהנין", "ולא", "מועלין", "בהן"]) ∧
    (misuse5537 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["מפני", "שהן", "ראויין", "להביא", "בכולן", "שלמים"]) ∧
    (misuse5537 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyForNaziriteAfterDeath
