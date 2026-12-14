import VerifiedTalmud.Catalog
/-! 23a:3. Difficulty 1 is the mishna’s permission to add readers, which Rabbi Yishmael forbids. Rabbi Akiva, abbreviated ר״ע in the next clause, would conflict over the six and seven readers instead. No: the other Tanna conflicts with the mishna’s six and seven readers, a difficulty other than adding. -/
namespace Talmud.TannaOfTheReadersMishna
open Catalog

def words : List String := ["מני", "אי", "ר'", "ישמעאל", "קשיא", "תוספת", "אי", "ר\"ע", "קשיא", "ששה", "ושבעה"]

abbrev difficulty (p : Person) : Nat := if p = «rabbi-yishmael-b-elisha» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 5 = ["אי", "ר'", "ישמעאל", "קשיא", "תוספת"]) ∧
    (difficulty «rabbi-yishmael-b-elisha» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["קשיא", "ששה", "ושבעה"]) ∧
    (difficulty «rabbi-yishmael-b-elisha» ≠ 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TannaOfTheReadersMishna
