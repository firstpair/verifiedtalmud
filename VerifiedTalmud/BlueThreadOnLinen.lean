import VerifiedTalmud.Catalog
/-! 4b:10. Restrict both materials to wool and linen as in the school of Rabbi Yishmael. Test both possible thread materials to isolate the force of the identification of blue thread as wool. -/
namespace Talmud.BlueThreadOnLinen
open Catalog

def words : List String := ["ותנא", "דבי", "רבי", "ישמעאל", "כל", "בגדים", "צמר", "ופשתים", "הם", "ואמר", "רחמנא", "עביד", "ליה", "תכלת", "ותכלת", "עמרא", "הוא", "וממאי", "דתכלת", "עמרא", "הוא", "מדשש", "כיתנא", "תכלת", "עמרא", "הוא"]

abbrev mixture (linenCloth woolThread : Bool) := linenCloth == woolThread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 5 = ["כל", "בגדים", "צמר", "ופשתים", "הם"] ∧
     (words.drop 11).take 6 = ["עביד", "ליה", "תכלת", "ותכלת", "עמרא", "הוא"]) ∧
    (mixture l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 5 = ["מדשש", "כיתנא", "תכלת", "עמרא", "הוא"]) ∧
    (mixture true w ≠ mixture false w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BlueThreadOnLinen
