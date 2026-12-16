import VerifiedTalmud.Catalog
/-! 3a:8. The aligned context identifies Moses speaking to Gad and Reuben. Under the chronology supplied by Numbers 32:21–22, the stipulated crossing follows the speech and precedes the return. The question tests Abaye’s earlier-warning reading against the future crossing. Give true the meaning earlier than the reference event. The next answer relies on context to distinguish the two occurrences. -/
namespace Talmud.TheJordanAndTheEarlierWarning
open Catalog

def words : List String := ["אלא", "מעתה", "(במדבר", "לב,", "כא)", "ועבר", "לכם", "כל", "חלוץ", "ה\"נ"]

abbrev earlier897 (event reference : Nat) := event < reference

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 5).take 4 = ["ועבר", "לכם", "כל", "חלוץ"]) else
  false

theorem textualCase (speech crossing back : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 5).take 4 = ["ועבר", "לכם", "כל", "חלוץ"]) ∧
    (speech < crossing → crossing < back → ¬ earlier897 crossing speech ∧ earlier897 crossing back) := by
  refine ⟨by decide, ?_⟩
  unfold earlier897
  omega

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 0).take 2 = ["אלא", "מעתה"] ∧
     (words.drop 5).take 4 = ["ועבר", "לכם", "כל", "חלוץ"]) ∧
    (¬ ∃ past : Bool, (past = true ↔ earlier897 1 2) ∧ (past = true ↔ earlier897 2 1)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, h, k⟩
  exact (by decide : ¬ earlier897 2 1) (k.mp (h.mpr (by decide)))

end Talmud.TheJordanAndTheEarlierWarning
