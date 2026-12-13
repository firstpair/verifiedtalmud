import VerifiedTalmud.Catalog
/-! 46a:24. Under the reading introduced by Rabbi Abbahu, both sets of witnesses can meet the image of spreading a garment without an actual garment. This distinguishes the two textual requirements. When a garment is present, the comparison with the witness reading still fails if and only if at least one side’s witnesses are missing. -/
namespace Talmud.AbbahuGarmentInterpretations
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "פרשו", "מה", "ששם", "לה", "כדתניא", "ופרשו", "השמלה", "מלמד", "שבאין", "עדים", "של", "זה", "ועדים", "של", "זה", "ובוררין", "את", "הדבר", "כשמלה", "חדשה", "רבי", "אליעזר", "בן", "יעקב", "אומר", "דברים", "ככתבן", "שמלה", "ממש"]

def figurative (his hers : Bool) := his && hers
def literal (cloth : Bool) := cloth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 12 = ["שבאין", "עדים", "של", "זה", "ועדים", "של", "זה", "ובוררין", "את", "הדבר", "כשמלה", "חדשה"] ∧
     (words.drop 23).take 9 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "דברים", "ככתבן", "שמלה", "ממש"]) ∧
    ((figurative a b = true ∧ literal c = false) ↔ a = true ∧ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 8 = ["ועדים", "של", "זה", "ובוררין", "את", "הדבר", "כשמלה", "חדשה"] ∧
     (words.drop 28).take 4 = ["דברים", "ככתבן", "שמלה", "ממש"]) ∧
    (literal true ≠ figurative a b ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbbahuGarmentInterpretations
