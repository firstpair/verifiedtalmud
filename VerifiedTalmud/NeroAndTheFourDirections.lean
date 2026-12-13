import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56a:6. Read arrival as arrival in Jerusalem in the narrative. Its four-direction report is equivalent to fixing Nero as the participant and obtaining that destination for every direction in the model. The first two reports alone do not entail the generalization. Two distinct assignments agree on east and west and disagree on whether the full account holds. -/
namespace Talmud.NeroAndTheFourDirections
open Catalog

def words : List String := ["שדר", "עלוייהו", "לנירון", "קיסר", "כי", "קאתי", "שדא", "גירא", "למזרח", "אתא", "נפל", "בירושלים", "למערב", "אתא", "נפל", "בירושלים", "לארבע", "רוחות", "השמים", "אתא", "נפל", "בירושלים"]

inductive Direction where
  | east | west | north | south
open Direction

def account (actor : Person) (arrives : Direction → Prop) :=
  actor = «nero-caesar» ∧ arrives east ∧ arrives west ∧ arrives north ∧ arrives south

def inPassage (p : Person) : Bool :=
  if p = «nero-caesar» then decide ((words.drop 2).take 2 = ["לנירון", "קיסר"]) else
  false

theorem textualCase (p : Person) (f : Direction → Prop) :
    (inPassage «nero-caesar» = true ∧
     (words.drop 8).take 8 = ["למזרח", "אתא", "נפל", "בירושלים", "למערב", "אתא", "נפל", "בירושלים"] ∧
     (words.drop 16).take 6 = ["לארבע", "רוחות", "השמים", "אתא", "נפל", "בירושלים"]) ∧
    (account p f ↔ p = «nero-caesar» ∧ ∀ d, f d) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨hp,e,w,n,s⟩
    refine ⟨hp,?_⟩
    intro d
    cases d <;> assumption
  · rintro ⟨hp,h⟩
    exact ⟨hp,h east,h west,h north,h south⟩

theorem consequence  :
    (inPassage «nero-caesar» = true ∧
     (words.drop 8).take 8 = ["למזרח", "אתא", "נפל", "בירושלים", "למערב", "אתא", "נפל", "בירושלים"]) ∧
    (∃ f g : Direction → Prop, f east ∧ f west ∧ g east ∧ g west ∧ account «nero-caesar» f ∧ ¬ account «nero-caesar» g) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun _ => True, fun d => d = east ∨ d = west, trivial,trivial,Or.inl rfl,Or.inr rfl,⟨rfl,trivial,trivial,trivial,trivial⟩,?_⟩
  intro h
  rcases h.2.2.2.1 with h | h <;> cases h

end Talmud.NeroAndTheFourDirections
