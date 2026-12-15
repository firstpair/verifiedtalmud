import VerifiedTalmud.Catalog
/-! 7a:15. Rava’s first case concerns someone still ritually pure. The parameter records the answer at the disputed stage only. During the first quarantine both agree to examine. Leave the later stage unnamed because the paragraph breaks off. -/
namespace Talmud.RavasTwoUndisputedExaminations
open Catalog

def words : List String := ["אמר", "רבא", "בטהור", "כ\"ע", "לא", "פליגי", "דלא", "חזו", "ליה", "בהסגר", "ראשון", "דכ\"ע", "לא", "פליגי", "דחזי", "ליה", "כי", "פליגי"]

inductive Stage where | unexamined | firstQuarantine | disputed deriving DecidableEq
abbrev examine (later : Bool) : Stage → Bool | .unexamined => false | .firstQuarantine => true | .disputed => later

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["בטהור", "כ\"ע", "לא", "פליגי", "דלא", "חזו", "ליה"]) ∧
    (examine l .unexamined = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Stage) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 9 = ["בהסגר", "ראשון", "דכ\"ע", "לא", "פליגי", "דחזי", "ליה", "כי", "פליגי"]) ∧
    (examine true .firstQuarantine = true ∧ (examine true s ≠ examine false s ↔ s = .disputed)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavasTwoUndisputedExaminations
