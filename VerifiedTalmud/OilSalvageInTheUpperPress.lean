import VerifiedTalmud.Catalog
/-! 20b:18. Count whole quarter-log measures recoverable in purity. The three entries record rescue, passive descent and active contamination. Eliezer agrees with Yehoshua here that the oil may descend on its own. -/
namespace Talmud.OilSalvageInTheUpperPress
open Catalog

def words : List String := ["ומנא", "תימרא", "דלהפסד", "מרובה", "חששו", "ולהפסד", "מועט", "לא", "חששו", "דתניא", "חבית", "של", "שמן", "תרומה", "שנשברה", "בגת", "העליונה", "ובתחתונה", "חולין", "טמאין", "מודה", "ר'", "אליעזר", "לר'", "יהושע", "שאם", "יכול", "להציל", "ממנה", "רביעית", "בטהרה", "יציל", "ואם", "לאו", "תרד", "ותטמא", "ואל", "יטמאנה", "ביד"]

abbrev oil114 (pureUnits : Nat) := if 1 ≤ pureUnits then (true,false,false) else (false,true,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 2 = ["לר'", "יהושע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 7 = ["שאם", "יכול", "להציל", "ממנה", "רביעית", "בטהרה", "יציל"]) ∧
    ((oil114 n).1 = true ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold oil114; split <;> simp_all

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 7 = ["ואם", "לאו", "תרד", "ותטמא", "ואל", "יטמאנה", "ביד"]) ∧
    (oil114 0 = (false,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilSalvageInTheUpperPress
