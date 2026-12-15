import VerifiedTalmud.Catalog
/-! 124b:22. The first flag marks two half olive-bulks of carcass skewered on a wood chip, the second that he moved them. Rabbi Akiva concedes that moving them makes him impure. The flesh on a wood chip is not itself carried, modeled as carriedDirectly true = false, yet the mover is impure. -/
namespace Talmud.AkivaConcedesTheSkeweredHalves
open Catalog

def words : List String := ["ת\"ש", "מודה", "ר\"ע", "בשני", "חצאי", "זיתים", "שתחבן", "בקיסם", "והסיטן", "שהוא", "טמא", "אמאי", "והא", "לאו", "נישא", "הוא", "ה\"נ", "במרודד"]

abbrev impureByMoving (skewered moved : Bool) : Bool := skewered && moved
abbrev carriedDirectly (onChip : Bool) : Bool := !onChip

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 8 = ["בשני", "חצאי", "זיתים", "שתחבן", "בקיסם", "והסיטן", "שהוא", "טמא"]) ∧
    (impureByMoving true true = true ∧ impureByMoving s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 4 = ["והא", "לאו", "נישא", "הוא"]) ∧
    (carriedDirectly true = false ∧ impureByMoving true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaConcedesTheSkeweredHalves
