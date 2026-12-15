import VerifiedTalmud.Catalog
/-! 59a:16. Reish Lakish’s objection to Rabbi Yoḥanan: by thought alone. The flags mark prior susceptibility, a thought and a physical change. Only by a change of action; a thought does not suffice. -/
namespace Talmud.VesselsDescendByThoughtAscendByAction
open Catalog

def words : List String := ["איתיביה", "ר\"ל", "לר'", "יוחנן", "כל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה", "ואין", "עולים", "מידי", "טומאתן", "אלא", "בשינוי", "מעשה"]

abbrev susceptible (wasSusceptible thought action : Bool) : Bool := if wasSusceptible then !action else thought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["כל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה"]) ∧
    (susceptible false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["ואין", "עולים", "מידי", "טומאתן", "אלא", "בשינוי", "מעשה"]) ∧
    (susceptible true true false = true ∧ susceptible true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsDescendByThoughtAscendByAction
