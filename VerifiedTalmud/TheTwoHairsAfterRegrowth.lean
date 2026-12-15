import VerifiedTalmud.Catalog
/-! 42a:5. Both candidate tests require that all the original hairs be removed. Count new growth separately. Contrast cumulative removal with requiring the whole head to be clear at completion. Abaye’s question is left open. -/
namespace Talmud.TheTwoHairsAfterRegrowth
open Catalog

def words : List String := ["בעי", "אביי", "נזיר", "שגילח", "ושייר", "שתי", "שערות", "צמח", "ראשו", "וחזר", "וגילחן", "מהו", "מי", "מעכבי", "או", "לא"]

abbrev complete (cumulative : Bool) (originalLeft regrown : Nat) := originalLeft = 0 ∧ (cumulative = true ∨ regrown = 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["בעי", "אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["נזיר", "שגילח", "ושייר", "שתי", "שערות"]) ∧
    (¬ complete true 2 n ∧ ¬ complete false 2 n) := by
  refine ⟨by decide, ?_⟩
  simp [complete]

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 9 = ["צמח", "ראשו", "וחזר", "וגילחן", "מהו", "מי", "מעכבי", "או", "לא"]) ∧
    ((complete true 0 n ∧ ¬ complete false 0 n) ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [complete]; omega

end Talmud.TheTwoHairsAfterRegrowth
