import VerifiedTalmud.Catalog
import VerifiedTalmud.HandlesCoveringsAndTheThreeTexts
/-! 118b:3–4, 118b:5, 118b:6. In the proposed explanation contribution to quantity is already excluded. Reuse the preceding result’s projection for entry and exit, both of which a handle has. Neither supplies a new consequence merely by comparison with a covering. An ordinary food covering adds a quantity effect beyond entry and exit. In the three-coordinate comparison only a handle already functioning as a cover has that effect. Restrict the choice to adding the quantity effect if available or repeating a transmission rule. Select the former just when it adds content. Rav Ḥaviva next offers a distinct reassignment for the carcass case. -/
namespace Talmud.ExpressingAnInferredRule
open Catalog

def paragraph3 : List String := ["אלא", "שומר", "דנבלה", "למה", "לי", "לגופיה"]
def paragraph4 : List String := ["ולמאי", "אי", "לאצטרופי", "אמרת", "לא", "מצטרף", "אי", "להכניס", "ולהוציא", "ק\"ו", "מיד", "אתיא", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]
def paragraph5 : List String := ["אי", "הכי", "שומר", "דעלמא", "אימא", "לך", "להכניס", "ומלתא", "דאתי", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]
def paragraph6 : List String := ["היכא", "דאיכא", "למידרש", "דרשינן"]
def context118bp7 : List String := ["רב", "חביבא", "אמר", "שאני", "שומר", "דנבלה", "כיון", "דמעשה", "יד", "קא", "עביד", "איד", "שדינן", "ליה"]
def context118bp2 : List String := ["אלא", "מעיקרא", "כי", "כתיבא", "יד", "אהכנסה", "כתיבא"]
def context118ap29 : List String := ["אלא", "אם", "אין", "ענין", "לשומר", "דנבלה", "תנהו", "ענין", "ליד", "דנבלה", "ואם", "אינו", "ענין", "ליד", "דנבלה", "תנהו", "ענין", "ליד", "דעלמא", "יד", "להוציא", "יד", "להכניס", "ושומר", "לצרף"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6

open HandlesCoveringsAndTheThreeTexts
def additional (available inferred : Bool) := available && !inferred
def allowedReading (joins newUse : Bool) := if newUse then joins else !joins

def inPassage (p : Person) : Bool :=
  if p = «rav-haviva» then decide ((context118bp7.drop 0).take 2 = ["רב", "חביבא"]) else
  false

theorem restatement (handle : Bool) :
    ((context118bp2.drop 0).take 7 = ["אלא", "מעיקרא", "כי", "כתיבא", "יד", "אהכנסה", "כתיבא"] ∧
     (words.drop 1).take 5 = ["שומר", "דנבלה", "למה", "לי", "לגופיה"] ∧
     (words.drop 18).take 8 = ["מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]) ∧
    ((effects true false).1 = (effects handle true).1 ∧ (effects true false).2.1 = (effects handle true).2.1 ∧ additional true true = false) := by
  refine ⟨by decide, ?_⟩
  cases handle <;> decide

theorem challenge (protector : Bool) :
    ((context118ap29.drop 19).take 6 = ["יד", "להוציא", "יד", "להכניס", "ושומר", "לצרף"] ∧
     (words.drop 28).take 5 = ["שומר", "דעלמא", "אימא", "לך", "להכניס"]) ∧
    (additional (effects false true).2.2 (effects true protector).2.2 = !protector) := by
  refine ⟨by decide, ?_⟩
  cases protector <;> decide

theorem preference (joins fresh : Bool) :
    (inPassage «rav-haviva» = true ∧
     (context118ap29.drop 19).take 6 = ["יד", "להוציא", "יד", "להכניס", "ושומר", "לצרף"] ∧
     (words.drop 41).take 4 = ["היכא", "דאיכא", "למידרש", "דרשינן"]) ∧
    ((allowedReading joins fresh = true ↔ joins = fresh) ∧ allowedReading true false = false) := by
  refine ⟨by decide, ?_⟩
  cases joins <;> cases fresh <;> decide

end Talmud.ExpressingAnInferredRule
