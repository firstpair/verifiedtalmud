import VerifiedTalmud.Catalog
/-! 19a:13. Starting from “a certain Jew” refers to Mordecai’s power, from “after these things” to Haman’s, and from “on that night” to the power of the miracle: three readings. The first flag marks starting at “a certain Jew”, the second starting at “after these things”; Mordecai’s introduction precedes Haman’s rise, so either start includes it. -/
namespace Talmud.WhoseActsOfPower
open Catalog

def words : List String := ["ומאן", "דאמר", "מאיש", "יהודי", "תוקפו", "של", "מרדכי", "ומ\"ד", "מאחר", "הדברים", "האלה", "תוקפו", "של", "המן", "ומ\"ד", "מבלילה", "ההוא", "תוקפו", "של", "נס"]

abbrev powerReadings (mordechai haman miracle : Nat) := mordechai + haman + miracle
abbrev includesHamansRise (startAtMordechai startAtHaman : Bool) := startAtMordechai || startAtHaman

def inPassage (p : Person) : Bool :=
  if p = «mordekhai» then decide ((words.drop 4).take 3 = ["תוקפו", "של", "מרדכי"]) else
  if p = «haman» then decide ((words.drop 11).take 3 = ["תוקפו", "של", "המן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 14).take 6 = ["ומ\"ד", "מבלילה", "ההוא", "תוקפו", "של", "נס"]) ∧
    (a = 1 → b = 1 → c = 1 → powerReadings a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold powerReadings
  omega

theorem consequence (h : Bool) :
    (inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 0).take 7 = ["ומאן", "דאמר", "מאיש", "יהודי", "תוקפו", "של", "מרדכי"]) ∧
    (includesHamansRise true h = true ∧ includesHamansRise false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhoseActsOfPower
