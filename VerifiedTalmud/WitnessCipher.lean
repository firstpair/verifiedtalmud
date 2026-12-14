import VerifiedTalmud.Catalog

namespace Talmud.WitnessCipher
open Catalog

/- SOURCE: Sukkah 52b:3.
MODELING: Use only the three interchanges required by the witness example attributed to Hiyya. Treat final nun as nun. The reporting name reads Yonatan in the original and Yohanan in the English. -/

inductive Letter where | mem | samekh | nun | he | vav | dalet

open Letter

def swap : Letter → Letter | mem => samekh | samekh => mem | nun => he | he => nun | vav => dalet | dalet => vav

def cipher (p : Person) (a b : List Letter) := p=«rabbi-chiyya» ∧ b=a.map swap

theorem reversible (a : List Letter) (b : List Letter) : cipher «rabbi-chiyya» a b → cipher «rabbi-chiyya» b a := by
  rintro ⟨_, rfl⟩
  refine ⟨rfl, ?_⟩
  induction a with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, ← ih]; cases x <;> rfl

theorem exampleHasUniqueSource (a : List Letter) : cipher «rabbi-chiyya» a [mem,nun,vav,nun] ↔ a=[samekh,he,dalet,he] := by
  constructor
  · intro h
    exact (reversible a _ h).2
  · rintro rfl
    exact ⟨rfl,rfl⟩

end Talmud.WitnessCipher
