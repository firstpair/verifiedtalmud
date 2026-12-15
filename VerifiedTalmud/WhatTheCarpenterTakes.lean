import VerifiedTalmud.Catalog
/-! 119b:17–18. The first flag marks the place of the mishna’s tanna, the second the smaller of two tools. Where the other tanna lived there was one tool, called ma‘atzad. There were two tools: the large one was called kashil and the small one ma‘atzad. -/
namespace Talmud.WhatTheCarpenterTakes
open Catalog

def paragraph17 : List String := ["מה", "שהחרש", "כו':", "ורמינהי", "מה", "שהחרש", "מוציא", "במעצד", "והנפסק", "במגירה", "הרי", "אלו", "של", "בעל", "הבית", "והיוצא", "מתחת", "מקדח", "ומתחת", "רהיטני", "והנגרר", "במגירה", "הרי", "אלו", "שלו"]
def paragraph18 : List String := ["אמר", "רבא", "באתרא", "דתנא", "דידן", "איכא", "תרתי", "חציני", "לרבתי", "קרי", "לה", "כשיל", "ולזוטרתי", "קרי", "לה", "מעצד", "באתרא", "דתנא", "ברא", "חד", "הוא", "דאיכא", "וקרו", "לה", "מעצד:"]

def words : List String := paragraph17 ++ paragraph18
abbrev calledMaatzad (ourTannasPlace small : Bool) : Bool := !ourTannasPlace || small

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["ורמינהי", "מה", "שהחרש", "מוציא", "במעצד"]) ∧
    (calledMaatzad false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 33).take 8 = ["לרבתי", "קרי", "לה", "כשיל", "ולזוטרתי", "קרי", "לה", "מעצד"]) ∧
    (calledMaatzad true false = false ∧ calledMaatzad true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatTheCarpenterTakes
