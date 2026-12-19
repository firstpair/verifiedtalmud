import VerifiedTalmud.Catalog
/-! 5a:4–10. Body or value. Limb for value. -/
namespace Talmud.BodilyOrMonetarySanctity
open Catalog

def paragraph4 : List String := ["ואפילו", "למ\"ד", "אין", "כולה", "עולה", "הני", "מילי", "דאקדיש", "דבר", "שאין", "הנשמה", "תלויה", "בו", "אבל", "דבר", "שהנשמה", "תלויה", "בו", "קדשה", "כולה"]
def paragraph5 : List String := ["(אלא)", "לא", "קשיא", "הא", "בקדושת", "הגוף", "הא", "בקדושת", "דמים"]
def paragraph6 : List String := ["והא", "מר", "הוא", "דאמר", "מקדיש", "זכר", "לדמיו", "קדוש", "קדושת", "הגוף"]
def paragraph7 : List String := ["לא", "קשיא", "הא", "דאקדיש", "כולה", "הא", "דאקדיש", "חד", "אבר"]
def paragraph8 : List String := ["חד", "אבר", "נמי", "איבעויי", "איבעיא", "לן", "דבעי", "רבה", "הקדיש", "אבר", "לדמיו", "מהו"]
def paragraph9 : List String := ["כי", "איבעי", "לן", "בתם", "הכא", "בבעל", "מום", "דומיא", "דחמור"]
def paragraph10 : List String := ["בעל", "מום", "נמי", "איבעויי", "איבעיא", "לן", "דבעי", "רבה", "דמי", "ראשי", "לגבי", "מזבח", "מהו", "כי", "אבעיא", "לן", "מקמי", "דאשמעה", "להא", "מתניתא", "השתא", "דשמעה", "הא", "מתניתא", "לא", "מיבעיא", "לן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev distinction5200 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 54).take 2 = ["דבעי", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 6 = ["הא", "בקדושת", "הגוף", "הא", "בקדושת", "דמים"]) ∧
    (distinction5200 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 56).take 4 = ["הקדיש", "אבר", "לדמיו", "מהו"]) ∧
    (distinction5200 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BodilyOrMonetarySanctity
