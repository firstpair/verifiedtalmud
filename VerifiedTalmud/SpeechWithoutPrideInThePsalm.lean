import VerifiedTalmud.Catalog
/-! 89a:10. Within Rabbi Yitzhak’s two examples assume humility. Contrast ordinary reticence with speaking words of Torah. The aligned exposition links equitable judgment with humility. Test pride even when speaking is called for. -/
namespace Talmud.SpeechWithoutPrideInThePsalm
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "מאי", "דכתיב", "(תהלים", "נח,", "ב)", "האמנם", "אלם", "צדק", "תדברון", "מישרים", "תשפטו", "בני", "אדם", "מה", "אומנותו", "של", "אדם", "בעולם", "הזה", "ישים", "עצמו", "כאלם", "יכול", "אף", "לדברי", "תורה", "תלמוד", "לומר", "צדק", "תדברון", "יכול", "יגיס", "דעתו", "ת\"ל", "מישרים", "תשפטו", "בני", "אדם"]

abbrev counsel (torah speaks proud : Bool) := (torah == speaks) && !proud

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 3 = ["ישים", "עצמו", "כאלם"] ∧
     (words.drop 25).take 8 = ["יכול", "אף", "לדברי", "תורה", "תלמוד", "לומר", "צדק", "תדברון"]) ∧
    (counsel t s false = true ↔ t = s) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 33).take 8 = ["יכול", "יגיס", "דעתו", "ת\"ל", "מישרים", "תשפטו", "בני", "אדם"]) ∧
    (counsel true s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpeechWithoutPrideInThePsalm
