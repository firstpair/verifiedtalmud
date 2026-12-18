import VerifiedTalmud.Catalog
/-! 82b:1. The flag says whether they thought he came for the same purpose. Let him in; he too comes for his needs. -/
namespace Talmud.LeaningOnHisStaff
open Catalog

def words : List String := ["נשען", "והולך", "על", "מקלו", "וכיון", "שהגיע", "אצל", "שבטו", "של", "שמעון", "אמר", "היכן", "מצינו", "ששבטו", "של", "לוי", "גדול", "משל", "שמעון", "אמרו", "הניחו", "לו", "אף", "הוא", "לעשות", "צרכיו", "נכנס", "התירו", "פרושין", "את", "הדבר"]

abbrev admitted2558 (sameNeed : Bool) : Bool := sameNeed

theorem textualCase  :
    ((words.drop 11).take 8 = ["היכן", "מצינו", "ששבטו", "של", "לוי", "גדול", "משל", "שמעון"]) ∧
    (admitted2558 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["אמרו", "הניחו", "לו", "אף", "הוא", "לעשות", "צרכיו", "נכנס"]) ∧
    (admitted2558 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeaningOnHisStaff
