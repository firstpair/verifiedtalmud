import VerifiedTalmud.Catalog
/-! 34b:6. Under Rabbi Abbahu’s comparison of Rabbi Yishmael and Rabbi Akiva, grouping versus separating the two acts changes the count only when both occur. This records the proposal before the objection. Across the four combinations of acts, separate counting never contributes more than one additional count. -/
namespace Talmud.AbbahuRivalCounts
open Catalog

def words : List String := ["והאמר", "רבי", "אבהו", "שחט", "וזרק", "איכא", "בינייהו", "לדברי", "רבי", "ישמעאל", "אינו", "חייב", "אלא", "אחת", "לדברי", "ר\"ע", "חייב", "שתים"]

def count (separate first second : Bool) := if first && second then (if separate then 2 else 1) else if first || second then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 13 = ["איכא", "בינייהו", "לדברי", "רבי", "ישמעאל", "אינו", "חייב", "אלא", "אחת", "לדברי", "ר\"ע", "חייב", "שתים"]) ∧
    (count true a b ≠ count false a b ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 8 = ["אינו", "חייב", "אלא", "אחת", "לדברי", "ר\"ע", "חייב", "שתים"]) ∧
    (count false a b ≤ count true a b ∧ count true a b ≤ count false a b + 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbbahuRivalCounts
