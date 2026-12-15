import VerifiedTalmud.Catalog
/-! 9a:15. Compare the original donkey in the aligned text with the general description of a carrier of people. Restrict the domain to two kinds of mounts that can carry people. -/
namespace Talmud.TheMountInTheGreekRendering
open Catalog

def words : List String := ["כי", "באפם", "הרגו", "שור", "וברצונם", "עקרו", "אבוס", "(בראשית", "מט,", "ו)", "ויקח", "משה", "את", "אשתו", "ואת", "בניו", "וירכיבם", "על", "נושא", "בני", "אדם", "(שמות", "ד,", "כ)"]

inductive Mount where | donkey | otherCarrier deriving DecidableEq
abbrev fits (general : Bool) (m : Mount) := general = true ∨ m = .donkey

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 10).take 2 = ["ויקח", "משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 16).take 5 = ["וירכיבם", "על", "נושא", "בני", "אדם"]) ∧
    (∀ m, fits false m → fits true m) := by
  refine ⟨by decide, ?_⟩
  intro m _; exact Or.inl rfl

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 18).take 3 = ["נושא", "בני", "אדם"]) ∧
    (fits true .otherCarrier ∧ ¬ fits false .otherCarrier) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMountInTheGreekRendering
