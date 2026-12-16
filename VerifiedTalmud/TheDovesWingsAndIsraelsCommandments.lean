import VerifiedTalmud.Catalog
/-! 49a:8. The question’s expression for dove’s wings returns verbatim in the Psalm. The protective function remains the same. Wings in the first clause correspond to commandments in the second. -/
namespace Talmud.TheDovesWingsAndIsraelsCommandments
open Catalog

def words : List String := ["ומאי", "שנא", "כנפי", "יונה", "משאר", "עופות", "משום", "דאמתיל", "כנסת", "ישראל", "ליונה", "שנאמר", "(תהלים", "סח,", "יד)", "כנפי", "יונה", "נחפה", "בכסף", "וגו'", "מה", "יונה", "כנפיה", "מגינות", "עליה", "אף", "ישראל", "מצות", "מגינות", "עליהן:"]

abbrev comparison119 := words.drop 20

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומאי", "שנא", "כנפי", "יונה", "משאר", "עופות"] ∧
     (words.drop 15).take 4 = ["כנפי", "יונה", "נחפה", "בכסף"]) ∧
    (words[2]? = words[15]? ∧ words[3]? = words[16]? ∧ words[16]? = some "יונה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 10 = ["מה", "יונה", "כנפיה", "מגינות", "עליה", "אף", "ישראל", "מצות", "מגינות", "עליהן:"]) ∧
    (comparison119[3]? = comparison119[8]? ∧ comparison119[2]? = some "כנפיה" ∧ comparison119[7]? = some "מצות") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDovesWingsAndIsraelsCommandments
