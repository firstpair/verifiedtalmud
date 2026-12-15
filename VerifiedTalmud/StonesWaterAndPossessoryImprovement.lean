import VerifiedTalmud.Catalog
/-! 53a:5–8. Use an increasing scale of ease, with a positive starting level for difficult but possible entry. Leave the reporting Asi unnumbered. Compare productive irrigation with mere protection from flooding. Hold intent to acquire that field fixed, without deciding title to the adjacent field. -/
namespace Talmud.StonesWaterAndPossessoryImprovement
open Catalog

def paragraph5 : List String := ["האי", "פרצה", "היכי", "דמי", "אילימא", "דמעיקרא", "הוו", "עיילי", "בה", "והשתא", "נמי", "עיילי", "בה", "מאי", "עבד", "ואלא", "דמעיקרא", "לא", "הוו", "עיילי", "בה", "והשתא", "קא", "עיילי", "בה", "טובא", "עבד", "לא", "צריכא", "דמעיקרא", "הוו", "עיילי", "בה", "בדוחקא", "והשתא", "עיילי", "בה", "ברווחא"]
def paragraph6 : List String := ["א\"ר", "אסי", "א\"ר", "יוחנן", "נתן", "צרור", "והועיל", "נטל", "צרור", "והועיל", "ה\"ז", "חזקה", "מאי", "נתן", "ומאי", "נטל"]
def paragraph7 : List String := ["אילימא", "נתן", "צרור", "וסכר", "מיא", "מינה", "נטל", "צרור", "ואפיק", "מיא", "מינה", "האי", "מבריח", "ארי", "מנכסי", "חברו", "הוא", "אלא", "נתן", "צרור", "דצמד", "לה", "מיא", "נטל", "צרור", "וארוח", "לה", "מיא"]
def paragraph8 : List String := ["ואמר", "רב", "אסי", "א\"ר", "יוחנן", "שתי", "שדות", "ומצר", "אחד", "ביניהן", "החזיק", "באחת", "מהן", "לקנותה", "קנאה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev improves (before after : Nat) := before < after
abbrev possession (productive _placed : Bool) := productive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (a d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 9 = ["דמעיקרא", "הוו", "עיילי", "בה", "בדוחקא", "והשתא", "עיילי", "בה", "ברווחא"] ∧
     (words.drop 42).take 6 = ["נתן", "צרור", "והועיל", "נטל", "צרור", "והועיל"]) ∧
    (0 < a → 0 < d → improves a (a+d) ∧ ¬ improves a a) := by
  refine ⟨by decide, ?_⟩
  unfold improves; omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 6 = ["האי", "מבריח", "ארי", "מנכסי", "חברו", "הוא"] ∧
     (words.drop 71).take 11 = ["אלא", "נתן", "צרור", "דצמד", "לה", "מיא", "נטל", "צרור", "וארוח", "לה", "מיא"] ∧
     (words.drop 92).take 5 = ["החזיק", "באחת", "מהן", "לקנותה", "קנאה"]) ∧
    (possession true p = true ∧ possession false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.StonesWaterAndPossessoryImprovement
