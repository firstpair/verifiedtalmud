import VerifiedTalmud.Catalog
/-! 88b:6–7. Sins: 0 forbidden relations, 1 false measures. The punishment for false measures is harsher, since “el” is written of them and “eleh” of relations. There it serves to exclude false measures from karet: relations carry karet, measures do not, yet their punishment is harsher. -/
namespace Talmud.PunishmentForFalseMeasures
open Catalog

def paragraph6 : List String := ["א\"ר", "לוי", "קשה", "עונשן", "של", "מדות", "יותר", "מעונשן", "של", "עריות", "שזה", "נאמר", "בהן", "(ויקרא", "יח,", "כד)", "אל", "וזה", "נאמר", "בהן", "(דברים", "כה,", "טז)", "אלה", "ומאי", "משמע", "דהאי", "אל", "קשה", "הוא", "דכתיב", "(יחזקאל", "יז,", "יג)", "ואת", "אילי", "הארץ", "לקח"]
def paragraph7 : List String := ["גבי", "עריות", "נמי", "הכתיב", "אלה", "ההוא", "למעוטי", "מדות", "מכרת"]

def words : List String := paragraph6 ++ paragraph7
abbrev harsher (sin : Nat) : Bool := sin = 1
abbrev hasKaret (sin : Nat) : Bool := sin = 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 1).take 3 = ["לוי", "קשה", "עונשן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 2).take 8 = ["קשה", "עונשן", "של", "מדות", "יותר", "מעונשן", "של", "עריות"]) ∧
    (harsher 1 = true ∧ harsher 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 44).take 3 = ["למעוטי", "מדות", "מכרת"]) ∧
    (hasKaret 0 = true ∧ hasKaret 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PunishmentForFalseMeasures
