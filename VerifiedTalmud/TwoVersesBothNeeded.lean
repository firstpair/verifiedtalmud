import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 70b:11–12. One verse serves obligatory offerings and the other voluntary ones. This is the answer given for Rabbi Elazar son of Rabbi Shimon after Rabbi’s source is stated. Count the spoon and the coal pan once each. -/
namespace Talmud.TwoVersesBothNeeded
open Catalog

def paragraph11 : List String := ["ורבי", "נפקא", "ליה", "ממבחר", "נדריך", "ורבי", "אלעזר", "ברבי", "שמעון", "חד", "בחובה", "וחד", "בנדבה", "וצריכי"]
def paragraph12 : List String := ["קידש", "ידיו", "ורגליו", "ת\"ר", "(ויקרא", "טז,", "כג)", "ובא", "אהרן", "אל", "אהל", "מועד", "למה", "הוא", "בא", "להוציא", "את", "הכף", "ואת", "המחתה"]

def words : List String := paragraph11 ++ paragraph12
abbrev covered (obligatory verseA verseB : Bool) := if obligatory then verseA else verseB

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["ורבי", "נפקא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 6).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  if p = «aaron» then decide ((words.drop 22).take 1 = ["אהרן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph11.drop 7).take 2 = ["ברבי", "שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 9).take 5 = ["חד", "בחובה", "וחד", "בנדבה", "וצריכי"]) ∧
    ((covered true a b = true ∧ covered false a b = true) ↔ (a = true ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k m : Nat) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 26).take 8 = ["למה", "הוא", "בא", "להוציא", "את", "הכף", "ואת", "המחתה"]) ∧
    (k = 1 → m = 1 → k + m = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoVersesBothNeeded
