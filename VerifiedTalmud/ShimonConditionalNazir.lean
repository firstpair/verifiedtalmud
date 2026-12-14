import VerifiedTalmud.Catalog
/-! 13a:2. In Rabbi Shimon’s declaration the coordinates represent the first and second periods. True means obligatory and false voluntary. Exhaust both possible answers to the question about the first child. Neither two voluntary periods nor two obligatory periods occur. -/
namespace Talmud.ShimonConditionalNazir
open Catalog

def words : List String := ["חזרה", "וילדה", "ה\"ז", "נזיר", "ר\"ש", "אומר", "יאמר", "אם", "הראשון", "בן", "קיימא", "הראשון", "חובה", "וזו", "נדבה", "ואם", "לאו", "הראשון", "נדבה", "וזו", "חובה:"]

abbrev obligations (viable : Bool) := (viable, !viable)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 8 = ["אם", "הראשון", "בן", "קיימא", "הראשון", "חובה", "וזו", "נדבה"] ∧
     (words.drop 15).take 6 = ["ואם", "לאו", "הראשון", "נדבה", "וזו", "חובה:"]) ∧
    ((obligations v).1 ≠ (obligations v).2) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["הראשון", "חובה", "וזו", "נדבה"] ∧
     (words.drop 17).take 4 = ["הראשון", "נדבה", "וזו", "חובה:"]) ∧
    ((obligations true = (a,b) ∨ obligations false = (a,b)) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShimonConditionalNazir
