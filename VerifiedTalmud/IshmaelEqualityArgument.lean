import VerifiedTalmud.Catalog
/-! 40b:6. The comparison is conditional on the monotonicity premise of Rabbi Yishmael’s inference. -/
namespace Talmud.IshmaelEqualityArgument
open Catalog

def words : List String := ["א\"ר", "ישמעאל", "ק\"ו", "ומה", "במקום", "שלא", "הושוה", "קרבן", "לקרבן", "השוה", "מעשים", "למעשים", "מקום", "שהשוה", "קרבן", "לקרבן", "אינו", "דין", "שישוה", "מעשה", "למעשה"]

def stronger (acts : Bool → Prop) := acts false → acts true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["א\"ר", "ישמעאל"]) else
  false

theorem transfer (acts : Bool → Prop) (h : stronger acts) (base : acts false) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 8 = ["במקום", "שלא", "הושוה", "קרבן", "לקרבן", "השוה", "מעשים", "למעשים"] ∧
     (words.drop 12).take 4 = ["מקום", "שהשוה", "קרבן", "לקרבן"]) ∧
    (acts true) := by
  refine ⟨by decide, ?_⟩
  exact h base

theorem limit  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 5 = ["אינו", "דין", "שישוה", "מעשה", "למעשה"]) ∧
    (∃ acts : Bool → Prop, acts false ∧ ¬ acts true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun b => b = false, rfl, by decide⟩

end Talmud.IshmaelEqualityArgument
