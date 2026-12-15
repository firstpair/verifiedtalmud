import VerifiedTalmud.Catalog
/-! 63a:7–9. Assume the stated services are complete. His interpretation requires a separate item worth a peruta. The baraita contrasts past and future service as consideration. Compare its wording with a fulfilled condition lacking separate money, before any reconciliation. -/
namespace Talmud.ServiceAsConditionOrConsideration
open Catalog

def paragraph7 : List String := ["מתני׳", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "על", "מנת", "שאדבר", "עליך", "לשלטון", "ואעשה", "עמך", "כפועל", "דבר", "עליה", "לשלטון", "ועשה", "עמה", "כפועל", "מקודשת", "ואם", "לאו", "אינה", "מקודשת"]
def paragraph8 : List String := ["גמ׳", "אמר", "ריש", "לקיש", "והוא", "שנתן", "לה", "שוה", "פרוטה", "ובשכר", "לא", "והתניא", "בשכר", "שהרכבתיך", "על", "החמור", "שהושבתיך", "בקרון", "או", "בספינה", "אינה", "מקודשת"]
def paragraph9 : List String := ["בשכר", "שארכיבך", "על", "החמור", "שאושיבך", "בקרון", "או", "בספינה", "מקודשת", "וכי", "תימא", "ה\"נ", "בדיהב", "לה", "שוה", "פרוטה", "והא", "בשכר", "קאמר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev conditionalGift (coin fulfilled : Bool) := coin && fulfilled
abbrev wageCase (future : Bool) := future

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 7 = ["דבר", "עליה", "לשלטון", "ועשה", "עמה", "כפועל", "מקודשת"] ∧
     (words.drop 27).take 8 = ["אמר", "ריש", "לקיש", "והוא", "שנתן", "לה", "שוה", "פרוטה"]) ∧
    (conditionalGift c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 4 = ["בשכר", "שהרכבתיך", "על", "החמור"] ∧
     (words.drop 48).take 4 = ["בשכר", "שארכיבך", "על", "החמור"] ∧
     (words.drop 64).take 3 = ["והא", "בשכר", "קאמר"]) ∧
    (wageCase f ≠ conditionalGift false true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ServiceAsConditionOrConsideration
