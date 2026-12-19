import VerifiedTalmud.Catalog
/-! 7a:1–2, 7a:7, 7a:16–18, 7a:22. Treat the objection as requiring an ordinary alternative explanation for survival of the ordeal. Rarity defeats that test without denying possibility. Knowing how to warn the husband provides a separate criterion. Equally trustworthy escorts can differ on this task. Take the name as already written. The examples of human frailty encourage an admission that can spare the written name from erasure before administering the water. Restrict the count to the listed ornaments she is wearing. The instruction across the page removes all of them. -/
namespace Talmud.OverseasWitnessesAndAdmonition
open Catalog

def paragraph1 : List String := ["יש", "לה", "עדים", "במדינת", "הים"]
def paragraph2 : List String := ["לא", "שכיחא"]
def paragraph7 : List String := ["לא", "הכא", "היינו", "טעמא", "דידעי", "לאתרויי", "ביה"]
def paragraph16 : List String := ["מתני׳", "היו", "מעלין", "אותה", "לבית", "דין", "הגדול", "שבירושלים", "ומאיימין", "עליה", "כדרך", "שמאיימין", "על", "עדי", "נפשות"]
def paragraph17 : List String := ["ואומר", "לה", "בתי", "הרבה", "יין", "עושה", "הרבה", "שחוק", "עושה", "הרבה", "ילדות", "עושה", "הרבה", "שכנים", "הרעים", "עושין"]
def paragraph18 : List String := ["עשי", "לשמו", "הגדול", "שנכתב", "בקדושה", "שלא", "ימחה", "על", "המים", "ואומר", "לפניה", "דברים", "שאינם", "כדי", "לשומען", "היא", "וכל", "משפחת", "בית", "אביה"]
def paragraph22 : List String := ["היתה", "מתכסה", "בלבנים", "מכסה", "בשחורים", "היה", "עליה", "כלי", "זהב"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph7 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph22
def context6bp18 : List String := ["ורבי", "שמעון", "נהי", "דוי\"ו", "לא", "דריש", "והא", "איכא"]
def context7ap6 : List String := ["תלמידי", "חכמים", "אין", "כולי", "עלמא", "לא", "לימא", "מסייע", "ליה", "לאידך", "דרב", "דאמר", "רב", "יהודה", "אמר", "רב", "לא", "שנו", "אלא", "כשרין", "אבל", "פרוצין", "אפילו", "עשרה", "נמי", "לא", "מעשה", "היה", "והוציאוה", "עשרה", "במטה"]
def context7bp1 : List String := ["וקטליאות", "נזמים", "וטבעות", "מעבירין", "ממנה", "כדי", "לנוולה", "ואחר", "כך", "מביא", "חבל", "מצרי", "וקושרו", "למעלה", "מדדיה"]
def ordinaryChallenge (possible common : Bool) := possible && common
def escort (trustworthy warns : Bool) := trustworthy && warns
def spared (acknowledges written : Bool) := acknowledges && written
def removeItems (wearing : Nat) := wearing - wearing
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context6bp18.drop 0).take 2 = ["ורבי", "שמעון"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context7ap6.drop 11).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context7ap6.drop 14).take 4 = ["אמר", "רב", "לא", "שנו"]) else
  false

theorem remote  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["יש", "לה", "עדים", "במדינת", "הים"] ∧
     (words.drop 5).take 2 = ["לא", "שכיחא"]) ∧
    (ordinaryChallenge true false = false ∧ ordinaryChallenge true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem escortSkill  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 3 = ["דידעי", "לאתרויי", "ביה"]) ∧
    (escort true true ≠ escort true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem beforeErasure  :
    ((words.drop 22).take 2 = ["ומאיימין", "עליה"] ∧
     (words.drop 32).take 3 = ["הרבה", "יין", "עושה"] ∧
     (words.drop 50).take 4 = ["שלא", "ימחה", "על", "המים"]) ∧
    (spared true true = true ∧ spared false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem ornaments (n : Nat) :
    ((words.drop 70).take 4 = ["היה", "עליה", "כלי", "זהב"]) ∧
    (((context7bp1.drop 1).take 4 = ["נזמים", "וטבעות", "מעבירין", "ממנה"]) ∧ (removeItems n = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [removeItems]

end Talmud.OverseasWitnessesAndAdmonition
