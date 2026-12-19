import VerifiedTalmud.Catalog
/-! 3b:22. Sages. Six. -/
namespace Talmud.CubitOfSixHandbreadths
open Catalog

def words : List String := ["מיתיבי", "כל", "אמות", "שאמרו", "חכמים", "באמה", "בת", "ששה", "ובלבד"]

abbrev handbreadths5151 : Nat := 6

theorem textualCase  :
    ((words.drop 1).take 4 = ["כל", "אמות", "שאמרו", "חכמים"]) ∧
    (handbreadths5151 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["באמה", "בת", "ששה", "ובלבד"]) ∧
    (handbreadths5151 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CubitOfSixHandbreadths
