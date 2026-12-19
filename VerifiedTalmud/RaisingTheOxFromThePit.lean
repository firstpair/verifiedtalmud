import VerifiedTalmud.Catalog
/-! 11a:4. The pit owner. The dead one. -/
namespace Talmud.RaisingTheOxFromThePit
open Catalog

def words : List String := ["והתניא", "אחרים", "אומרים", "מניין", "שעל", "בעל", "הבור", "להעלות", "שור", "מבורו", "ת\"ל", "(שמות", "כא,", "לד)", "כסף", "ישיב", "לבעליו", "והמת"]

abbrev pitOwner4091 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 7 = ["מניין", "שעל", "בעל", "הבור", "להעלות", "שור", "מבורו"]) ∧
    (pitOwner4091 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["כסף", "ישיב", "לבעליו", "והמת"]) ∧
    (pitOwner4091 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RaisingTheOxFromThePit
