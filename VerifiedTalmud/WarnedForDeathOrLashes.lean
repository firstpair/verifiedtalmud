import VerifiedTalmud.Catalog
/-! 13b:17. One warned of the death penalty is not both flogged and put to death. Where he was warned of lashes. Rabbi Yishmael holds lashes are given for a prohibition that serves as the warning for a court-imposed death penalty; his disputant’s name is abbreviated. -/
namespace Talmud.WarnedForDeathOrLashes
open Catalog

def words : List String := ["רבא", "אמר", "אתרו", "ביה", "לקטלא", "כ\"ע", "לא", "פליגי", "דאין", "לוקה", "ומת", "כי", "פליגי", "דאתרו", "ביה", "למלקות", "רבי", "ישמעאל", "סבר", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "לוקין", "עליו", "ור\"ע", "סבר", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "אין", "לוקין", "עליו"]

abbrev flogged (warnedForDeath followsYishmael : Bool) := !warnedForDeath && followsYishmael

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "אתרו"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 3 = ["רבי", "ישמעאל", "סבר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 3 = ["אתרו", "ביה", "לקטלא"] ∧
     (words.drop 8).take 3 = ["דאין", "לוקה", "ומת"]) ∧
    (flogged true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 5 = ["כי", "פליגי", "דאתרו", "ביה", "למלקות"] ∧
     (words.drop 19).take 4 = ["לאו", "שניתן", "לאזהרת", "מיתת"]) ∧
    (flogged false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WarnedForDeathOrLashes
