import VerifiedTalmud.Catalog
/-! 58b:5–6. Track the proposed maternal restriction under the sister reading, without deciding the underlying dispute. Use the two relationships in the objection and vary the side of kinship. -/
namespace Talmud.SisterLanguageAndTheNieceObjection
open Catalog

def paragraph5 : List String := ["ת\"ש", "(בראשית", "כ,", "יב)", "וגם", "אמנה", "אחותי", "בת", "אבי", "היא", "אך", "לא", "בת", "אמי", "מכלל", "דבת", "האם", "אסורה"]
def paragraph6 : List String := ["ותסברא", "אחותו", "הואי", "בת", "אחיו", "הואי", "וכיון", "דהכי", "הוא", "לא", "שנא", "מן", "האב", "ולא", "שנא", "מן", "האם", "שריא", "אלא", "התם", "הכי", "קאמר", "ליה", "קורבא", "דאחות", "אית", "לי", "בהדה", "מאבא", "ולא", "מאמא"]

def words : List String := paragraph5 ++ paragraph6
abbrev distinguishes (sister maternal : Bool) := sister && maternal

theorem textualCase (m : Bool) :
    ((words.drop 6).take 12 = ["אחותי", "בת", "אבי", "היא", "אך", "לא", "בת", "אמי", "מכלל", "דבת", "האם", "אסורה"]) ∧
    (distinguishes true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 21).take 3 = ["בת", "אחיו", "הואי"] ∧
     (words.drop 27).take 9 = ["לא", "שנא", "מן", "האב", "ולא", "שנא", "מן", "האם", "שריא"]) ∧
    (distinguishes false m = distinguishes false (!m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SisterLanguageAndTheNieceObjection
