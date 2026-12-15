import VerifiedTalmud.Catalog
/-! 58a:1–3. The ordinary communal offering is held fixed. The hypothesis extends it to an individual pledge. Yohanan’s use of the verse defeats the proposed individual analogue even if pledged. -/
namespace Talmud.YochanansReadingOfTheCommunalLoaves
open Catalog

def paragraph1 : List String := ["ור'", "יוחנן", "האי", "אותם", "מאי", "עביד", "ליה"]
def paragraph2 : List String := ["מיבעי", "ליה", "לכדתניא", "יכול", "יהא", "יחיד", "מתנדב", "ומביא", "כיוצא", "בה", "נדבה", "וקורא", "אני", "בה", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמור", "ועשית"]
def paragraph3 : List String := ["ת\"ל", "(ויקרא", "ב,", "יב)", "קרבן", "ראשית", "תקריבו", "ציבור", "אמרתי", "לך", "ולא", "יחיד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev initial (community promised : Bool) := community || promised
abbrev finalRule (community _promised : Bool) := community

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["יכול", "יהא", "יחיד", "מתנדב", "ומביא", "כיוצא", "בה", "נדבה"]) ∧
    (initial false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 5 = ["ציבור", "אמרתי", "לך", "ולא", "יחיד"]) ∧
    ((initial c p ≠ finalRule c p) ↔ c = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.YochanansReadingOfTheCommunalLoaves
