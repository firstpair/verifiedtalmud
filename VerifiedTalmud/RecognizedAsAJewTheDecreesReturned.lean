import VerifiedTalmud.Catalog
/-! 17a:15. The first flag marks that they recognized him, the second that the decrees had been annulled. Once they recognized him, they reinstated the decrees. The first flag marks decrees in force, the second that someone was sent. With the decrees in force and no envoy yet, someone had to go and annul them. Rabbi Reuven ben Isterobeli is named only in the English of this paragraph. -/
namespace Talmud.RecognizedAsAJewTheDecreesReturned
open Catalog

def words : List String := ["הכירו", "בו", "שהוא", "יהודי", "החזירום", "אמרו", "מי", "ילך", "ויבטל", "הגזרות"]

abbrev decreesInForce (recognized annulled : Bool) : Bool := recognized || !annulled
abbrev needEnvoy (inForce sent : Bool) : Bool := inForce && !sent

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["הכירו", "בו", "שהוא", "יהודי", "החזירום"]) ∧
    (decreesInForce true a = true ∧ decreesInForce false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 6).take 4 = ["מי", "ילך", "ויבטל", "הגזרות"]) ∧
    (needEnvoy true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RecognizedAsAJewTheDecreesReturned
