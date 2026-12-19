import VerifiedTalmud.Catalog
/-! 2b:18–21. The mnemonic introduces challenges to Rabba’s account of Rabbi Shimon. A sin offering can be pinched on either part of the altar. The observed height therefore never refutes the designation by itself. Test upper squeezing as evidence against a sin offering. Sprinkling below may have preceded this act, so the apparent counterexample needs an observation excluding that history. -/
namespace Talmud.WhatAPinchAboveTheLineProves
open Catalog

def paragraph18 : List String := ["(סי'", "עולה", "עולה", "מלק", "ומיצה", "חטאת", "העוף", "קדשי", "קדשים", "קדשים", "קלים)"]
def paragraph19 : List String := ["אלא", "מעתה", "עולת", "העוף", "שמלקה", "למעלה", "משום", "חטאת", "העוף", "תרצה", "מעשיה", "מוכיחין", "עליה", "דעולת", "העוף", "היא", "דאי", "חטאת", "העוף", "היא", "למטה", "הוי", "עביד", "לה"]
def paragraph20 : List String := ["אטו", "חטאת", "העוף", "למעלה", "מי", "ליתא", "האמר", "מר", "מליקה", "בכל", "מקום", "במזבח", "כשרה"]
def paragraph21 : List String := ["עולת", "העוף", "שמיצה", "דמה", "למעלה", "לשם", "חטאת", "העוף", "תרצה", "מעשיה", "מוכיחין", "עליה", "דעולת", "העוף", "היא", "דאי", "חטאת", "העוף", "היא", "למטה", "הוה", "עביד", "לה", "הזאה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def context2bp14 : List String := ["אמר", "רבה", "לא", "קשיא", "כאן", "בשינוי", "קודש", "כאן", "בשינוי", "בעלים"]
def context2bp16 : List String := ["א\"ל", "מעשיה", "מוכיחין", "דקאמר", "ר\"ש", "סברא", "היא", "דר\"ש", "דריש", "טעמא", "דקרא"]
def context2bp17 : List String := ["מחשבה", "דלא", "מינכרא", "פסל", "רחמנא", "מחשבה", "דמינכרא", "לא", "פסל", "רחמנא"]
def context3ap1 : List String := ["אמרי", "דילמא", "מיצוי", "דבתר", "הזאה", "הוא", "דאמר", "מר", "מיצה", "דמה", "בכל", "מקום", "במזבח", "כשירה"]
inductive Act where
  | pinch | squeeze
  deriving DecidableEq
def possibleSin (stage : Act) (above priorSprinkle : Bool) := match stage with
  | .pinch => true
  | .squeeze => !above || priorSprinkle
def refuted (stage : Act) (above : Bool) := !possibleSin stage above false && !possibleSin stage above true
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context2bp14.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «shimon-bar-yochai» then decide ((context2bp16.drop 3).take 2 = ["דקאמר", "ר\"ש"]) else
  false

theorem textualCase (above prior : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["עולה", "עולה", "מלק", "ומיצה"] ∧
     (words.drop 13).take 7 = ["עולת", "העוף", "שמלקה", "למעלה", "משום", "חטאת", "העוף"] ∧
     (words.drop 43).take 5 = ["מליקה", "בכל", "מקום", "במזבח", "כשרה"]) ∧
    (((context2bp17.drop 5).take 5 = ["מחשבה", "דמינכרא", "לא", "פסל", "רחמנא"]) ∧ (refuted .pinch above = false ∧ possibleSin .pinch above prior = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases above <;> cases prior <;> decide

theorem consequence (prior : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 8 = ["עולת", "העוף", "שמיצה", "דמה", "למעלה", "לשם", "חטאת", "העוף"] ∧
     (words.drop 63).take 9 = ["דאי", "חטאת", "העוף", "היא", "למטה", "הוה", "עביד", "לה", "הזאה"]) ∧
    (((context2bp17.drop 5).take 5 = ["מחשבה", "דמינכרא", "לא", "פסל", "רחמנא"] ∧ (context3ap1.drop 1).take 5 = ["דילמא", "מיצוי", "דבתר", "הזאה", "הוא"] ∧ (context3ap1.drop 8).take 6 = ["מיצה", "דמה", "בכל", "מקום", "במזבח", "כשירה"]) ∧ ((possibleSin .squeeze true prior = true ↔ prior = true) ∧ refuted .squeeze true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

end Talmud.WhatAPinchAboveTheLineProves
