import VerifiedTalmud.Catalog
/-! 19b:9. Each interpretation begins by repeating the final word of the quoted command. The first identifies prayer as a distinct setting. The second limits the subject of permitted speech by excluding other matters. -/
namespace Talmud.TwoReadingsOfSpeakingOfThem
open Catalog

def words : List String := ["ת\"ר", "(דברים", "ו,", "ז)", "ודברת", "בם", "בם", "ולא", "בתפלה", "ודברת", "בם", "בם", "יש", "לך", "רשות", "לדבר", "ולא", "בדברים", "אחרים"]

abbrev first159 := (words.drop 4).take 3
abbrev exclusion159 := (words.drop 7).take 2
abbrev refrain159 := ["ודברת","בם","בם"]

theorem textualCase  :
    ((words.drop 4).take 5 = ["ודברת", "בם", "בם", "ולא", "בתפלה"] ∧
     (words.drop 9).take 7 = ["ודברת", "בם", "בם", "יש", "לך", "רשות", "לדבר"]) ∧
    (first159 = refrain159 ∧ (words.drop 9).take 3 = refrain159) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["ולא", "בתפלה"] ∧
     (words.drop 16).take 3 = ["ולא", "בדברים", "אחרים"]) ∧
    (exclusion159 = ["ולא","בתפלה"] ∧ words.drop (words.length - 3) = ["ולא","בדברים","אחרים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfSpeakingOfThem
