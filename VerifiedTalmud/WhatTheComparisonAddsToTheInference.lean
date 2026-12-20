import VerifiedTalmud.Catalog
/-! 133b:16. Formalize only the textual argument about Rav Pappa’s ruling. Permission alone supports the inference from exceptional treatment only when an ordinary prohibition would otherwise have applied. Treat the comparison to two named items as an independent argument for the classification given by the passage. No clinical conclusion is assumed. -/
namespace Talmud.WhatTheComparisonAddsToTheInference
open Catalog

def words : List String := ["ודומיא", "דאיספלנית", "וכמון", "מה", "איספלנית", "וכמון", "כי", "לא", "עביד", "סכנה", "הוא", "אף", "ה\"נ", "כי", "לא", "עביד", "סכנה", "הוא:"]
def context133bp14 : List String := ["מוצצין", "וכו':", "אמר", "רב", "פפא", "האי", "אומנא", "דלא", "מייץ", "סכנה", "הוא", "ועברינן", "ליה"]
def context133bp15 : List String := ["פשיטא", "מדקא", "מחללי", "עליה", "שבתא", "סכנה", "הוא", "מהו", "דתימא", "האי", "דם", "מיפקד", "פקיד", "קמ\"ל", "חבורי", "מיחבר"]


def inference (ordinaryBarrier exceptionUsed comparison : Bool) :=
  (ordinaryBarrier && exceptionUsed) || comparison

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context133bp14.drop 2).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem suppressedPremise (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context133bp15.drop 1).take 6 = ["מדקא", "מחללי", "עליה", "שבתא", "סכנה", "הוא"] ∧
     (context133bp15.drop 7).take 9 = ["מהו", "דתימא", "האי", "דם", "מיפקד", "פקיד", "קמ\"ל", "חבורי", "מיחבר"] ∧
     (words.drop 0).take 3 = ["ודומיא", "דאיספלנית", "וכמון"]) ∧
    (inference b true false ≠ inference b false false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem additionalAnalogy (b e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context133bp15.drop 1).take 6 = ["מדקא", "מחללי", "עליה", "שבתא", "סכנה", "הוא"] ∧
     (context133bp15.drop 7).take 9 = ["מהו", "דתימא", "האי", "דם", "מיפקד", "פקיד", "קמ\"ל", "חבורי", "מיחבר"] ∧
     (words.drop 3).take 8 = ["מה", "איספלנית", "וכמון", "כי", "לא", "עביד", "סכנה", "הוא"] ∧
     (words.drop 11).take 7 = ["אף", "ה\"נ", "כי", "לא", "עביד", "סכנה", "הוא:"]) ∧
    (inference b e true ≠ inference b e false ↔ b = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.WhatTheComparisonAddsToTheInference
