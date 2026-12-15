import VerifiedTalmud.Catalog
import VerifiedTalmud.ExactWordsBeforeEquivalentWords
/-! 4a:11. Model only the lexical objection. Hold the remaining requirements of the analogy fixed. Use the school of Rabbi Yishmael’s identification of returning and coming in this setting. No general rule of precedence is assumed. -/
namespace Talmud.ReturnAndArrivalAsEquivalentWords
open Catalog

def words : List String := ["מאי", "נפקא", "מינה", "והא", "תנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"]

abbrev matchAvailable (sameWord equivalent : Bool) := sameWord || equivalent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["ר'", "ישמעאל"]) else
  false

abbrev parallelWords := (words.drop 1).take 20

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 4 = ["ושב", "הכהן", "ובא", "הכהן"] ∧
     parallelWords = ((Talmud.ExactWordsBeforeEquivalentWords.paragraph8).drop 1).take 20) ∧
    (matchAvailable false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 6 = ["זו", "היא", "שיבה", "זו", "היא", "ביאה"]) ∧
    (matchAvailable s true ≠ matchAvailable s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReturnAndArrivalAsEquivalentWords
