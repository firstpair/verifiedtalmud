import VerifiedTalmud.Catalog
/-! 37b:7–8. The flags mark the comparison with the beheaded heifer and death by the sword: at the neck, as there. The flags mark the heifer and the duty to choose a good death. Rav Naḥman, citing Rabba bar Avuha, reads “love your neighbour as yourself”, so the condemned is not killed at the nape. -/
namespace Talmud.ChooseAGoodDeath
open Catalog

def paragraph7 : List String := ["(דברים", "כא,", "ט)", "ואתה", "תבער", "הדם", "הנקי", "מקרבך", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "מנין", "למומתים", "בסייף", "שהוא", "מן", "הצואר", "ת\"ל", "ואתה", "תבער", "הדם", "הנקי", "מקרבך", "הוקשו", "כל", "שופכי", "דמים", "לעגלה", "ערופה", "מה", "להלן", "מן", "הצואר", "אף", "שופכי", "דמים", "מן", "הצואר"]
def paragraph8 : List String := ["אי", "מה", "להלן", "בקופיץ", "וממול", "עורף", "אף", "כאן", "בקופיץ", "וממול", "עורף", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]

def words : List String := paragraph7 ++ paragraph8
abbrev fromNeck (comparedToHeifer sword : Bool) := comparedToHeifer && sword
abbrev atNape (heifer prettyDeath : Bool) := heifer && !prettyDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 51).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 55).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 25).take 10 = ["הוקשו", "כל", "שופכי", "דמים", "לעגלה", "ערופה", "מה", "להלן", "מן", "הצואר"]) ∧
    (fromNeck true true = true ∧ fromNeck false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 63).take 7 = ["ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]) ∧
    (atNape true false = true ∧ atNape h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ChooseAGoodDeath
