import VerifiedTalmud.Catalog
/-! 36a:7. Compare only the shared question of liability for the fine in the case of an ailonit. Use true for Rabbi Meir and false for the Sages in the suggested attribution. -/
namespace Talmud.AilonitAndTwoAuthorities
open Catalog

def words : List String := ["איילונית", "אין", "לה", "לא", "קנס", "ולא", "פיתוי", "ורמינהי", "החרשת", "והשוטה", "והאיילונית", "יש", "להן", "קנס", "ויש", "להן", "טענת", "בתולים", "והא", "מאי", "רומיא", "הא", "ר\"מ", "הא", "רבנן", "ודקארי", "לה", "מאי", "קארי", "לה"]

abbrev fine (meir : Bool) := !meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["איילונית", "אין", "לה", "לא", "קנס", "ולא", "פיתוי"] ∧
     (words.drop 10).take 4 = ["והאיילונית", "יש", "להן", "קנס"]) ∧
    (¬ ∃ f : Bool, f = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_, rfl, h⟩
  contradiction

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 4 = ["הא", "ר\"מ", "הא", "רבנן"]) ∧
    (fine a ≠ fine b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AilonitAndTwoAuthorities
