import VerifiedTalmud.Catalog
/-! 61b:3. Distinguish capacity for purification by the waters and susceptibility to corpse impurity. An inference from the former to the latter alone admits the proposed asymmetry. Model the coupled reading of the verse as a biconditional of capacities, independent of whether an actual sprinkling takes place. -/
namespace Talmud.CapacityForPurificationAndImpurity
open Catalog

def words : List String := ["ואימא", "טהרה", "הוא", "דלא", "הויא", "ליה", "טומאה", "הויא", "ליה", "א\"ק", "ואיש", "אשר", "יטמא", "ולא", "יתחטא"]

def weak (purifies susceptible : Prop) := purifies → susceptible
def linked (purifies susceptible : Prop) := susceptible ↔ purifies

theorem textualCase  :
    ((words.drop 0).take 9 = ["ואימא", "טהרה", "הוא", "דלא", "הויא", "ליה", "טומאה", "הויא", "ליה"]) ∧
    (weak False True ∧ ¬ linked False True) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => trivial, fun h => h.mp trivial⟩

theorem consequence (P I : Prop) :
    ((words.drop 9).take 6 = ["א\"ק", "ואיש", "אשר", "יטמא", "ולא", "יתחטא"]) ∧
    (linked P I → (¬ P ↔ ¬ I)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨fun np i => np (h.mp i), fun ni p => ni (h.mpr p)⟩

end Talmud.CapacityForPurificationAndImpurity
