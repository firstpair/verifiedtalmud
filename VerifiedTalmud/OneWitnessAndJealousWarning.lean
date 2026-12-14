import VerifiedTalmud.Catalog
/-! 9a:6–10. Two, not one, when there was no jealous warning and seclusion. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat. Then even one witness suffices; a claim of an “open entrance” counts like two witnesses. -/
namespace Talmud.OneWitnessAndJealousWarning
open Catalog

def paragraph6 : List String := ["ומי", "אמר", "רבי", "אלעזר", "הכי", "והאמר", "רבי", "אלעזר", "אין", "האשה", "נאסרת", "על", "בעלה", "אלא", "על", "עסקי", "קינוי", "וסתירה", "וכמעשה", "שהיה"]
def paragraph7 : List String := ["ותסברא", "מעשה", "שהיה", "בקינוי", "וסתירה", "הוה", "ועוד", "מי", "אסרוה"]
def paragraph8 : List String := ["הא", "לא", "קשיא", "הכי", "קאמר", "אין", "האשה", "נאסרת", "על", "בעלה", "אלא", "על", "עסקי", "קינוי", "וסתירה", "ממעשה", "שהיה", "דלא", "הוה", "קינוי", "וסתירה", "ולא", "איתסרא", "מכל", "מקום", "קשיא", "קינוי", "וסתירה", "אין", "פתח", "פתוח", "לא"]
def paragraph9 : List String := ["ולטעמיך", "קינוי", "וסתירה", "אין", "עדים", "לא"]
def paragraph10 : List String := ["אלא", "הכי", "קאמר", "אין", "האשה", "נאסרת", "על", "בעלה", "בעד", "אחד", "אלא", "בשני", "עדים", "וקינוי", "וסתירה", "אפילו", "בעד", "אחד", "נמי", "ופתח", "פתוח", "כשני", "עדים", "דמי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev forbidden (witnesses : Nat) (warnedSecluded : Bool) : Bool := decide (2 ≤ witnesses) || (warnedSecluded && decide (1 ≤ witnesses))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 3 = ["אלעזר", "הכי", "והאמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 70).take 10 = ["אין", "האשה", "נאסרת", "על", "בעלה", "בעד", "אחד", "אלא", "בשני", "עדים"]) ∧
    (forbidden 1 false = false ∧ forbidden 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 80).take 6 = ["וקינוי", "וסתירה", "אפילו", "בעד", "אחד", "נמי"]) ∧
    (forbidden 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessAndJealousWarning
