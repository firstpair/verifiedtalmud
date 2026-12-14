import VerifiedTalmud.Catalog
/-! 23a:7. The third flag records knowing whether the offering comes for good or for evil. The model follows the corrected reading of the verse given in this paragraph. -/
namespace Talmud.FoolsOffering
open Catalog

def words : List String := ["כי", "אינם", "יודעים", "לעשות", "רע", "אי", "הכי", "צדיקים", "נינהו", "אלא", "אל", "תהי", "ככסילים", "שחוטאים", "ומביאים", "קרבן", "ואינם", "יודעים", "אם", "על", "הטובה", "הם", "מביאים", "אם", "על", "הרעה", "הם", "מביאים", "אמר", "הקב\"ה", "בין", "טוב", "לרע", "אינן", "מבחינים", "והם", "מביאים", "קרבן", "לפני"]

abbrev fool (sins brings knows : Bool) := sins && brings && !knows

theorem textualCase (k : Bool) :
    ((words.drop 13).take 3 = ["שחוטאים", "ומביאים", "קרבן"]) ∧
    (fool true true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s b k : Bool) :
    ((words.drop 30).take 5 = ["בין", "טוב", "לרע", "אינן", "מבחינים"]) ∧
    (fool s b k = true → k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases k <;> decide

end Talmud.FoolsOffering
