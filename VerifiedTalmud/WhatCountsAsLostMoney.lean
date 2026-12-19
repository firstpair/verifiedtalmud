import VerifiedTalmud.Catalog
/-! 29a:8. On Rav Yosef’s account ordinary loss is already covered by paid custody. Thus if the mishnah meant only ordinary loss, Rabbi Tarfon’s permission to use the money would not distinguish the cases. Read “lost” as a loss through overpowering circumstances. In this comparison borrower-level liability extends to the shipwreck while ordinary paid custody does not. -/
namespace Talmud.WhatCountsAsLostMoney
open Catalog

def words : List String := ["והא", "אבדו", "קתני"]

def context29ap3 : List String := ["אמר", "לך", "רב", "יוסף", "בגניבה", "ואבידה", "דכ\"ע", "לא", "פליגי", "דחייב", "כי", "פליגי", "באונסין", "דשואל", "ר\"ט", "סבר", "שרו", "ליה", "רבנן", "לאשתמושי", "בגוייהו", "והוה", "ליה", "שואל", "עלייהו", "ור\"ע", "סבר", "לא", "שרו", "ליה", "רבנן", "לאשתמושי", "בגוייהו", "הלכך", "לא", "הוי", "שואל", "עלייהו"]
def context29ap7 : List String := ["ולפיכך", "דרבי", "טרפון", "למה", "לי", "הכי", "קאמר", "כיון", "דשרו", "ליה", "רבנן", "לאשתמושי", "בגוייהו", "כמאן", "דאישתמש", "בגוייהו", "דמי", "וחייב", "באחריותן"]
def context29bp1 : List String := ["כדרבה", "דאמר", "רבה", "נגנבו", "בלסטים", "מזויין", "אבדו", "שטבעה", "ספינתו", "בים"]
def responsible (borrower extraordinary : Bool) := borrower || !extraordinary
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context29ap3.drop 0).take 4 = ["אמר", "לך", "רב", "יוסף"]) else
  if p = «rabbi-tarfon» then decide ((context29ap7.drop 1).take 2 = ["דרבי", "טרפון"]) else
  if p = «rabbah-b-nachmani» then decide ((context29bp1.drop 0).take 3 = ["כדרבה", "דאמר", "רבה"]) else
  false

theorem textualCase (borrower : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 3 = ["והא", "אבדו", "קתני"]) ∧
    (responsible borrower false = true) := by
  refine ⟨by decide, ?_⟩
  cases borrower <;> decide

theorem consequence (borrower : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 2 = ["אבדו", "קתני"]) ∧
    (((context29bp1.drop 6).take 4 = ["אבדו", "שטבעה", "ספינתו", "בים"]) ∧ (responsible borrower true = borrower)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases borrower <;> decide

end Talmud.WhatCountsAsLostMoney
