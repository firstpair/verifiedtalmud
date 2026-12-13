import VerifiedTalmud.Catalog
import VerifiedTalmud.NameWitnesses
/-! SOURCE: NameWitnesses collects eighteen positions from fifteen
paragraphs, keyed by source and number within the pair of names.
MODEL: recover a name from the pointed text at the exact occurrence.
This tests recoverability, not which witness is earlier. -/
namespace Talmud.OccurrenceLookup
open Catalog

open NameWitnesses
open NameWitnesses.Row
def locate (rows : List Row) (k : String × Nat) : Option Person :=
  (rows.find? (fun r => position r == k)).bind (fun r => decode r.pointed)

theorem roundtrip (rows : List Row) (uniq : (rows.map position).Nodup)
    (r : Row) (mem : r ∈ rows) : locate rows (position r)=decode r.pointed := by
  induction rows with
  | nil => simp at mem
  | cons a xs ih =>
    simp only [List.map_cons,List.nodup_cons] at uniq
    rcases List.mem_cons.mp mem with h | h
    · subst r; simp [locate]
    · have d : position a ≠ position r := fun e =>
        uniq.1 (e.symm ▸ List.mem_map_of_mem h)
      have step := ih uniq.2 h
      simpa [locate,d] using step

theorem sufficient : correct (fun r => locate sample (position r)) := by
  intro r h
  exact roundtrip _ distinct.1 _ h

theorem sameParagraph :
    locate sample ("Jerusalem Talmud Ketubot 10:3:2",1)=some «rabbi-yochanan-b-napacha» ∧
    locate sample ("Jerusalem Talmud Ketubot 10:3:2",2)=some «rabbi-yonatan» ∧
    locate sample ("Jerusalem Talmud Ketubot 10:3:2",3)=none := by decide

theorem ruin : locate sample ("Jerusalem Talmud Eruvin 8:3:4",1)=some «rabbi-yochanan-b-napacha» ∧
    locate sample ("Jerusalem Talmud Eruvin 8:3:4",2)=some «rabbi-yonatan» := by decide

theorem failure (f : String → Option Person)
    (h : ∀ r ∈ sample, f r.ref=decode r.pointed) : False :=
  notByParagraph (fun t _ => f t) h

theorem stable (a b : List Row) (ha : (a.map position).Nodup)
    (hb : (b.map position).Nodup) (r : Row) (ia : r ∈ a) (ib : r ∈ b) :
    locate a (position r)=locate b (position r) := by
  rw [roundtrip a ha r ia,roundtrip b hb r ib]

end Talmud.OccurrenceLookup
