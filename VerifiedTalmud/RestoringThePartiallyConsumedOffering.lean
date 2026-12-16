import VerifiedTalmud.Catalog
/-! 83b:7. The preceding exchange contrasts burnt offering parts with incense. Under the assumption that these are the two alternatives, only the former are restored. The other tanna here is Rabbi Yehoshua. If the straightforward reading already supplies the rule, additional evidence changes nothing. Without it, the extra evidence matters. -/
namespace Talmud.RestoringThePartiallyConsumedOffering
open Catalog

def words : List String := ["ואידך", "לאו", "ממילא", "ש\"מ", "דעכולי", "עולה", "מהדרינן:"]

abbrev restore981 (burnt incense : Bool) := burnt && !incense
abbrev evidence981 (plain extra : Bool) := plain || extra

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 1 = ["ואידך"]) else
  false

theorem textualCase (b i : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 7 = ["ואידך", "לאו", "ממילא", "ש\"מ", "דעכולי", "עולה", "מהדרינן:"]) ∧
    (b ≠ i → (restore981 b i = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 6 = ["לאו", "ממילא", "ש\"מ", "דעכולי", "עולה", "מהדרינן:"]) ∧
    (evidence981 p true = evidence981 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RestoringThePartiallyConsumedOffering
