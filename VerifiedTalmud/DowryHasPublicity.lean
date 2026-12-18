import VerifiedTalmud.Catalog
/-! 51a:1–5. The flags say whether the amount is fixed and publicized. It is publicized, as if written. -/
namespace Talmud.DowryHasPublicity
open Catalog

def paragraph1 : List String := ["או", "דלמא", "קצובין", "ואע\"פ", "שאינן", "כתובים"]
def paragraph2 : List String := ["ת\"ש", "דאיתמר", "מי", "שמת", "והניח", "שתי", "בנות", "ובן", "וקדמה", "הראשונה", "ונטלה", "עישור", "נכסים", "ולא", "הספיקה", "שניה", "לגבות", "עד", "שמת", "הבן"]
def paragraph3 : List String := ["א\"ר", "יוחנן", "שניה", "ויתרה", "וא\"ל", "ר'", "חנינא", "גדולה", "מזו", "אמרו", "מוציאין", "לפרנסה", "ואין", "מוציאין", "למזונות", "ואת", "אמרת", "שניה", "ויתרה"]
def paragraph4 : List String := ["והא", "פרנסה", "דמיקץ", "קייצא", "מיכתב", "לא", "כתיבא", "וקא", "מוציאה"]
def paragraph5 : List String := ["שאני", "פרנסה", "כיון", "דאית", "לה", "קלא", "כמאן", "דכתיבא", "דמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev collects2831 (fixed publicized : Bool) : Bool := fixed && publicized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 31).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 6 = ["או", "דלמא", "קצובין", "ואע\"פ", "שאינן", "כתובים"]) ∧
    (collects2831 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 54).take 9 = ["שאני", "פרנסה", "כיון", "דאית", "לה", "קלא", "כמאן", "דכתיבא", "דמי"]) ∧
    (collects2831 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DowryHasPublicity
