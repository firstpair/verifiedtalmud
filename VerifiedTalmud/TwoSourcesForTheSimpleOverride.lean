import VerifiedTalmud.Catalog
/-! 58a:5–7. The pair indicates reliance on fringes and on the head clause respectively for a prohibition alone. Restrict to the two allocations in this exchange and leave the substance of Rava’s exposition to the continuation. -/
namespace Talmud.TwoSourcesForTheSimpleOverride
open Catalog

def paragraph5 : List String := ["אלא", "דכ\"ע", "הקפת", "כל", "הראש", "שמה", "הקפה", "ומאן", "דמוקים", "לקרא", "למידחי", "ל\"ת", "ועשה", "לאו", "גרידא", "מנליה"]
def paragraph6 : List String := ["יליף", "מגדילים", "דאמר", "קרא", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "ותניא", "לא", "תלבש", "שעטנז", "הא", "גדילים", "תעשה", "לך", "מהם"]
def paragraph7 : List String := ["ומאן", "דנפקא", "ליה", "מראשו", "מ\"ט", "לא", "נפקא", "ליה", "מגדילים", "אמר", "לך", "לכדרבא", "הוא", "דאתא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev source (headForDouble : Bool) := (headForDouble, !headForDouble)
abbrev reserved (headForDouble : Bool) := !(source headForDouble).1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 46).take 1 = ["לכדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["ומאן", "דמוקים", "לקרא", "למידחי", "ל\"ת", "ועשה", "לאו", "גרידא", "מנליה"] ∧
     (words.drop 16).take 2 = ["יליף", "מגדילים"]) ∧
    (source true = (true,false) ∧ reserved true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 35).take 14 = ["ומאן", "דנפקא", "ליה", "מראשו", "מ\"ט", "לא", "נפקא", "ליה", "מגדילים", "אמר", "לך", "לכדרבא", "הוא", "דאתא"]) ∧
    (reserved h = true ↔ (source h).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoSourcesForTheSimpleOverride
