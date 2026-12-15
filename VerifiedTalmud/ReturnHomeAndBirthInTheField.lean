import VerifiedTalmud.Catalog
/-! 11b:5–6. The account places the return home after conception and before the birth in the field. Compare the adjacent words in the narrative and the Song of Songs quotation in the same paragraph. -/
namespace Talmud.ReturnHomeAndBirthInTheField
open Catalog

def paragraph5 : List String := ["ומוליכות", "אצל", "בעליהן", "לשדה", "ומרחיצות", "אותן", "וסכות", "אותן", "ומאכילות", "אותן", "ומשקות", "אותן", "ונזקקות", "להן", "בין", "שפתים", "שנאמר", "(תהלים", "סח,", "יד)", "אם", "תשכבון", "בין", "שפתים", "וגו'", "בשכר", "תשכבון", "בין", "שפתים", "זכו", "ישראל", "לביזת", "מצרים", "שנאמר", "(תהלים", "סח,", "יד)", "כנפי", "יונה", "נחפה", "בכסף", "ואברותיה", "בירקרק", "חרוץ"]
def paragraph6 : List String := ["וכיון", "שמתעברות", "באות", "לבתיהם", "וכיון", "שמגיע", "זמן", "מולדיהן", "הולכות", "ויולדות", "בשדה", "תחת", "התפוח", "שנאמר", "(שיר", "השירים", "ח,", "ה)", "תחת", "התפוח", "עוררתיך", "וגו'"]

def words : List String := paragraph5 ++ paragraph6
abbrev earlier66 (a b : String) := words.idxOf a < words.idxOf b ∧ words.idxOf b < words.length

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומוליכות", "אצל", "בעליהן", "לשדה"] ∧
     (words.drop 44).take 4 = ["וכיון", "שמתעברות", "באות", "לבתיהם"] ∧
     (words.drop 52).take 3 = ["הולכות", "ויולדות", "בשדה"]) ∧
    (earlier66 "לשדה" "שמתעברות" ∧ earlier66 "שמתעברות" "לבתיהם" ∧ earlier66 "לבתיהם" "בשדה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 5 = ["ויולדות", "בשדה", "תחת", "התפוח", "שנאמר"] ∧
     (words.drop 62).take 3 = ["תחת", "התפוח", "עוררתיך"]) ∧
    ((paragraph6.drop (paragraph6.idxOf "בשדה" + 1)).take 2 = ["תחת","התפוח"] ∧ (paragraph6.drop (paragraph6.idxOf "ה)" + 1)).take 2 = ["תחת","התפוח"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnHomeAndBirthInTheField
