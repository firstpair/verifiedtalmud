import VerifiedTalmud.Catalog
/-! 39b:20. The mishna names mountains, hills, seas, rivers and wildernesses. Slaughter for the sake of any listed object is not valid. The first flag marks such intent, the second slaughter for its proper purpose. -/
namespace Talmud.SlaughterForMountainsAndRivers
open Catalog

def words : List String := ["מתני׳", "השוחט", "לשם", "הרים", "לשם", "גבעות", "לשם", "ימים", "לשם", "נהרות", "לשם", "מדברות", "שחיטתו", "פסולה"]

abbrev listed : List String := ["mountains", "hills", "seas", "rivers", "wildernesses"]
abbrev valid (forListed forHeaven : Bool) : Bool := forHeaven && !forListed

theorem textualCase  :
    ((words.drop 2).take 10 = ["לשם", "הרים", "לשם", "גבעות", "לשם", "ימים", "לשם", "נהרות", "לשם", "מדברות"]) ∧
    (listed.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 12).take 2 = ["שחיטתו", "פסולה"]) ∧
    (valid true h = false ∧ valid false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SlaughterForMountainsAndRivers
