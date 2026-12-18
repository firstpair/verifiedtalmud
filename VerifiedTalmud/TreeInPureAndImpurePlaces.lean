import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40b:6–7. The first flag says the trunk stands in a pure place, the second that the overhanging branches are cut (the sufferings of this world). Its trunk is in an impure place; cutting its branches leaves it wholly impure. It is wholly pure only when the trunk is pure and the branches are cut. -/
namespace Talmud.TreeInPureAndImpurePlaces
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "רבי", "אלעזר", "ברבי", "צדוק", "למה", "צדיקים", "נמשלים", "בעולם", "הזה", "לאילן", "שכולו", "עומד", "במקום", "טהרה", "ונופו", "נוטה", "למקום", "טומאה", "נקצץ", "נופו", "כולו", "עומד", "במקום", "טהרה", "כך", "הקב\"ה", "מביא", "יסורים", "על", "צדיקים", "בעולם", "הזה", "כדי", "שיירשו", "העולם", "הבא", "שנאמר", "(איוב", "ח,", "ז)", "והיה", "ראשיתך", "מצער", "ואחריתך", "ישגה", "מאד"]
def paragraph7 : List String := ["ולמה", "רשעים", "דומים", "בעולם", "הזה", "לאילן", "שכולו", "עומד", "במקום", "טומאה", "ונופו", "נוטה", "למקום", "טהרה", "נקצץ", "נופו", "כולו", "עומד", "במקום", "טומאה", "כך", "הקב\"ה", "משפיע", "להן", "טובה", "לרשעים", "בעולם", "הזה", "כדי", "לטורדן", "ולהורישן", "למדריגה", "התחתונה", "שנאמר", "(משלי", "יד,", "יב)", "יש", "דרך", "ישר", "לפני", "איש", "ואחריתה", "דרכי", "מות"]

def words : List String := paragraph6 ++ paragraph7
abbrev whollyPure (trunkPure branchesCut : Bool) : Bool := trunkPure && branchesCut


def participant (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((paragraph6.drop 2).take 4 = ["רבי", "אלעזר", "ברבי", "צדוק"]) else
  false

theorem textualCase  :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 20).take 6 = ["נקצץ", "נופו", "כולו", "עומד", "במקום", "טהרה"]) ∧
    (whollyPure true true = true ∧ whollyPure true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 54).take 8 = ["שכולו", "עומד", "במקום", "טומאה", "ונופו", "נוטה", "למקום", "טהרה"]) ∧
    (whollyPure a b = true ↔ (a = true ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TreeInPureAndImpurePlaces
