import VerifiedTalmud.Catalog
/-! 5a:1–3. The document has the power of marital exit while money redeems dedicated property and second tithe. Neither set of capacities contains the other. Grant entry by money. An implication from exit to entry then holds even if exit by money fails. The reverse is raised as a question. -/
namespace Talmud.WhyTheDocumentAnalogyNeedsAVerse
open Catalog

def paragraph1 : List String := ["ומנין", "שאף", "בשטר", "ודין", "הוא", "ומה", "כסף", "שאין", "מוציא", "מכניס", "שטר", "שמוציא", "אינו", "דין", "שמכניס"]
def paragraph2 : List String := ["מה", "לכסף", "שכן", "פודין", "בו", "הקדש", "ומעשר", "שני", "תאמר", "שטר", "שאין", "פודין", "בו", "הקדש", "ומעשר", "שני", "דכתיב", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו"]
def paragraph3 : List String := ["אמר", "קרא", "(דברים", "כד,", "ב)", "ויצאה", "והיתה", "מקיש", "הויה", "ליציאה", "מה", "יציאה", "בשטר", "אף", "הויה", "נמי", "בשטר", "ואקיש", "נמי", "יציאה", "להויה", "מה", "הויה", "בכסף", "אף", "יציאה", "בכסף"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev dominates112 (exit redemption : Bool) (otherExit otherRedemption : Bool) := (!otherExit || exit) && (!otherRedemption || redemption)

theorem textualCase  :
    ((words.drop 6).take 4 = ["כסף", "שאין", "מוציא", "מכניס"] ∧
     (words.drop 10).take 2 = ["שטר", "שמוציא"] ∧
     (words.drop 15).take 8 = ["מה", "לכסף", "שכן", "פודין", "בו", "הקדש", "ומעשר", "שני"]) ∧
    (dominates112 true false false true = false ∧ dominates112 false true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (exitByMoney : Bool) :
    ((words.drop 44).take 5 = ["ויצאה", "והיתה", "מקיש", "הויה", "ליציאה"] ∧
     (words.drop 56).take 4 = ["ואקיש", "נמי", "יציאה", "להויה"]) ∧
    ((!exitByMoney || true) = true ∧ ((!true || exitByMoney) = true ↔ exitByMoney = true)) := by
  refine ⟨by decide, ?_⟩
  cases exitByMoney <;> decide

end Talmud.WhyTheDocumentAnalogyNeedsAVerse
