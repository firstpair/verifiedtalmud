import VerifiedTalmud.Catalog
/-! 129b:12. As a limb from the living, yes; as a limb from a corpse, no: one kind. Rabbi Shimon (ר"ש, taken as Rabbi Shimon bar Yoḥai) says in general it does not; the English adds the condition that it lacks an olive-bulk of flesh, kept here as the second flag. -/
namespace Talmud.LimbOfACorpseWithoutFlesh
open Catalog

def words : List String := ["ר'", "שמעון", "בעלמא", "קאי", "דקאמר", "תנא", "קמא", "האבר", "מטמא", "משום", "אבר", "מן", "החי", "ואין", "מטמא", "משום", "אבר", "מן", "המת", "אלמא", "אבר", "המת", "בעלמא", "מטמא", "ואמר", "ליה", "ר\"ש", "אבר", "המת", "בעלמא", "לא", "מטמא"]

abbrev kinds (asLiving asCorpse : Bool) : Nat := (if asLiving then 1 else 0) + (if asCorpse then 1 else 0)
abbrev corpseLimbImpure (shimonView oliveOfFlesh : Bool) : Bool := !shimonView || oliveOfFlesh

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 12 = ["האבר", "מטמא", "משום", "אבר", "מן", "החי", "ואין", "מטמא", "משום", "אבר", "מן", "המת"]) ∧
    (kinds true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 5 = ["אבר", "המת", "בעלמא", "לא", "מטמא"]) ∧
    (corpseLimbImpure true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LimbOfACorpseWithoutFlesh
