import VerifiedTalmud.Catalog
/-! 43a:7–9. First flag: the claimant is the widow (else the daughter); second: the estate is small. In a small estate the widow is sustained and the daughter goes begging. Rabbi Yose, whom he cites, is left unnamed (Tanna or Amora unclear). First flag: the earnings came in the father’s lifetime; second: she is sustained from the estate. Rav Sheshet’s view gives her earnings to the brothers when she is sustained; the mishna says so only of what came in the father’s life. -/
namespace Talmud.WidowSustainedBeforeTheDaughter
open Catalog

def paragraph7 : List String := ["למימרא", "דבתו", "עדיפא", "ליה", "מאלמנתו", "והאמר", "רבי", "אבא", "א\"ר", "יוסי", "עשו", "אלמנה", "אצל", "הבת", "כבת", "אצל", "אחין", "בנכסין", "מועטין"]
def paragraph8 : List String := ["מה", "הבת", "אצל", "אחין", "הבת", "ניזונת", "והאחין", "ישאלו", "על", "הפתחים", "אף", "אלמנה", "אצל", "הבת", "אלמנה", "ניזונת", "והבת", "תשאל", "על", "הפתחים", "לענין", "זילותא", "אלמנתו", "עדיפא", "ליה", "לענין", "הרווחה", "בתו", "עדיפא", "ליה"]
def paragraph9 : List String := ["מתיב", "רב", "יוסף", "מעשה", "ידיה", "ומציאתה", "אע\"פ", "שלא", "גבתה", "מת", "האב", "הרי", "הן", "של", "אחין", "טעמא", "דבחיי", "האב", "הא", "לאחר", "מיתת", "האב", "לעצמה", "מאי", "לאו", "בניזונת", "לא", "בשאינה", "ניזונת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev sustained (widow smallEstate : Bool) : Bool := widow || !smallEstate
abbrev earningsToBrothers (inFathersLife sustainedFromEstate : Bool) : Bool := inFathersLife || sustainedFromEstate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 6).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 50).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 9 = ["עשו", "אלמנה", "אצל", "הבת", "כבת", "אצל", "אחין", "בנכסין", "מועטין"]) ∧
    (sustained true s = true ∧ sustained false true = false ∧ sustained w false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 49).take 6 = ["מתיב", "רב", "יוסף", "מעשה", "ידיה", "ומציאתה"]) ∧
    (earningsToBrothers true s = true ∧ earningsToBrothers false true = true ∧ earningsToBrothers false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WidowSustainedBeforeTheDaughter
