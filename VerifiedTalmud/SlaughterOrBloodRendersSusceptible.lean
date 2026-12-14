import VerifiedTalmud.Catalog
/-! 35b:7–9. The first flag marks Rav Asi’s reading, the second slaughter as opposed to its blood. In his reading slaughter does and blood does not. Rabbi Shimon, cited by abbreviation, is not linked. In the other reading, blood is not alone in rendering susceptible; slaughter does as well. The first flag false marks this reading, and then both slaughter and blood render. -/
namespace Talmud.SlaughterOrBloodRendersSusceptible
open Catalog

def paragraph7 : List String := ["ר\"ש", "אומר", "הוכשרו", "בשחיטה:", "אמר", "רב", "אסי", "אומר", "היה", "ר\"ש", "שחיטתו", "מכשרת", "ולא", "דם"]
def paragraph8 : List String := ["לימא", "מסייע", "ליה", "ר\"ש", "אומר", "הוכשרו", "בשחיטה", "מאי", "לאו", "בשחיטה", "ולא", "בדם", "לא", "אף", "בשחיטה"]
def paragraph9 : List String := ["ת\"ש", "אמר", "להן", "ר\"ש", "וכי", "הדם", "מכשיר", "והלא", "שחיטה", "מכשרת", "ה\"ק", "להן", "וכי", "דם", "בלבד", "מכשיר", "אף", "שחיטה", "נמי", "מכשרת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev renders (asiReading bySlaughter : Bool) := bySlaughter || !asiReading

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 4).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     (words.drop 10).take 4 = ["שחיטתו", "מכשרת", "ולא", "דם"]) ∧
    (renders true true = true ∧ renders true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 41).take 8 = ["וכי", "דם", "בלבד", "מכשיר", "אף", "שחיטה", "נמי", "מכשרת"]) ∧
    (renders false s = true ∧ renders true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaughterOrBloodRendersSusceptible
