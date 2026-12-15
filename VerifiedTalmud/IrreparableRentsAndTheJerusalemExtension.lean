import VerifiedTalmud.Catalog
/-! 26a:1. Count father and mother separately and the cities of Judea as one class. Read the blessing euphemism as a curse. Track only the direction specified here without deciding other approaches to the city. -/
namespace Talmud.IrreparableRentsAndTheJerusalemExtension
open Catalog

def words : List String := ["ואלו", "קרעין", "שאין", "מתאחין", "הקורע", "על", "אביו", "ועל", "אמו", "ועל", "רבו", "שלימדו", "תורה", "ועל", "נשיא", "ועל", "אב", "ב\"ד", "ועל", "שמועות", "הרעות", "ועל", "ברכת", "השם", "ועל", "ספר", "תורה", "שנשרף", "ועל", "ערי", "יהודה", "ועל", "המקדש", "ועל", "ירושלים", "וקורע", "על", "מקדש", "ומוסיף", "על", "ירושלים"]

inductive Cause where | father | mother | teacher | nasi | chief | news | curse | scroll | cities | temple | jerusalem deriving DecidableEq
abbrev irreparable := [Cause.father,.mother,.teacher,.nasi,.chief,.news,.curse,.scroll,.cities,.temple,.jerusalem]
abbrev extend (before after : Cause) := before = .temple ∧ after = .jerusalem

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואלו", "קרעין", "שאין", "מתאחין"] ∧
     (words.drop 24).take 11 = ["ועל", "ספר", "תורה", "שנשרף", "ועל", "ערי", "יהודה", "ועל", "המקדש", "ועל", "ירושלים"]) ∧
    (irreparable.length = 11 ∧ irreparable.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 6 = ["וקורע", "על", "מקדש", "ומוסיף", "על", "ירושלים"]) ∧
    (irreparable.drop 9 = [.temple,.jerusalem] ∧ extend .temple .jerusalem ∧ ¬ extend .jerusalem .temple) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IrreparableRentsAndTheJerusalemExtension
