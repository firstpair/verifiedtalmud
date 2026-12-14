import VerifiedTalmud.Catalog
/-! 52a:10. The first flag marks that it set its eyes on the Temple; the second that Torah scholars were there, whom it killed along with the destruction. Abaye reads “it has done great things” as: against Torah scholars more than all others. The model ranks a scholar above anyone else. -/
namespace Talmud.EvilInclinationAndTheTwoTemples
open Catalog

def words : List String := ["והדחתיו", "אל", "ארץ", "ציה", "ושממה", "למקום", "שאין", "בני", "אדם", "מצויין", "להתגרות", "בהן", "את", "פניו", "אל", "הים", "הקדמוני", "שנתן", "עיניו", "במקדש", "ראשון", "והחריבו", "והרג", "תלמידי", "חכמים", "שבו", "וסופו", "אל", "הים", "האחרון", "שנתן", "עיניו", "במקדש", "שני", "והחריבו", "והרג", "תלמידי", "חכמים", "שבו", "ועלה", "באשו", "ותעל", "צחנתו", "שמניח", "אומות", "העולם", "ומתגרה", "בשונאיהם", "של", "ישראל", "כי", "הגדיל", "לעשות", "אמר", "אביי", "ובתלמידי", "חכמים", "יותר", "מכולם"]

abbrev attackedTemple (eyesSet scholarsThere : Bool) := eyesSet && scholarsThere
abbrev provocation (scholar : Bool) : Nat := if scholar then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 53).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 9 = ["שנתן", "עיניו", "במקדש", "ראשון", "והחריבו", "והרג", "תלמידי", "חכמים", "שבו"]) ∧
    (attackedTemple true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 53).take 6 = ["אמר", "אביי", "ובתלמידי", "חכמים", "יותר", "מכולם"]) ∧
    (provocation o ≤ provocation true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.EvilInclinationAndTheTwoTemples
