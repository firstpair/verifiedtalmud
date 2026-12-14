import VerifiedTalmud.Catalog
/-! 4a:11. The flags record that circling a palm is the same as its returning and that Rabbi Eliezer disagrees with Rabbi Yishmael’s measure there. If circling and returning are different measures, no contradiction arises whatever Rabbi Eliezer held there. -/
namespace Talmud.CirclingAndReturningOfAPalm
open Catalog

def words : List String := ["קס\"ד", "היינו", "הקפת", "דקל", "היינו", "חזרת", "דקל", "התם", "א\"ר", "ישמעאל", "כדי", "הקפת", "דקל", "ופליג", "ר\"א", "עליה", "הכא", "אמר", "ר'", "אליעזר", "כדי", "חזרת", "דקל"]

abbrev contradiction (circlingIsReturning eliezerDisagreesThere : Bool) := circlingIsReturning && eliezerDisagreesThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 4 = ["ישמעאל", "כדי", "הקפת", "דקל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 4 = ["אמר", "ר'", "אליעזר", "כדי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 5 = ["ישמעאל", "כדי", "הקפת", "דקל", "ופליג"]) ∧
    (contradiction c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 7 = ["הכא", "אמר", "ר'", "אליעזר", "כדי", "חזרת", "דקל"]) ∧
    (contradiction false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CirclingAndReturningOfAPalm
