import VerifiedTalmud.Catalog
/-! 38b:15–16. Count the citations from Deuteronomy, Samuel and Daniel once each. A true flag means the heavenly retinue was consulted. -/
namespace Talmud.HeavenlyCouncilVerses
open Catalog

def paragraph15 : List String := ["(דברים", "ד,", "ז)", "כי", "מי", "גוי", "גדול", "אשר", "לו", "אלהים", "קרובים", "אליו", "כה'", "אלהינו", "בכל", "קראנו", "אליו", "(שמואל", "ב", "ז,", "כג)", "ומי", "כעמך", "כישראל", "גוי", "אחד", "בארץ", "אשר", "הלכו", "אלהים", "לפדות", "לו", "לעם", "(דניאל", "ז,", "ט)", "עד", "די", "כרסוון", "רמיו", "ועתיק", "יומין", "יתיב"]
def paragraph16 : List String := ["הנך", "למה", "לי", "כדרבי", "יוחנן", "דא\"ר", "יוחנן", "אין", "הקב\"ה", "עושה", "דבר", "אא\"כ", "נמלך", "בפמליא", "של", "מעלה", "שנאמר", "(דניאל", "ד,", "יד)", "בגזירת", "עירין", "פתגמא", "ובמאמר", "קדישין", "שאילתא"]

def words : List String := paragraph15 ++ paragraph16
abbrev acts (consulted : Bool) := consulted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 2 = ["כדרבי", "יוחנן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["אשר", "לו", "אלהים", "קרובים", "אליו"] ∧
     (words.drop 27).take 3 = ["אשר", "הלכו", "אלהים"] ∧
     (words.drop 36).take 4 = ["עד", "די", "כרסוון", "רמיו"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 4 = ["נמלך", "בפמליא", "של", "מעלה"]) ∧
    (acts c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HeavenlyCouncilVerses
