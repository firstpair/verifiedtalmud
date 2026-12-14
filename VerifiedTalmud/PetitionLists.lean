import VerifiedTalmud.Catalog

namespace Talmud.PetitionLists
open Catalog

/- SOURCE: Berakhot 55a:9–10.
MODELING: Compare the two lists by literal topics. Treat a good king as a good leader only conditionally. Assume dream is separate from the proclamation topics. -/

def petition (p : Person) (king : Prop) (year : Prop) (dream : Prop) := p=rav ∧ (king ∨ year ∨ dream)

def proclamation (p : Person) (famine : Prop) (plenty : Prop) (leader : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (famine ∨ plenty ∨ leader)

theorem sharedTopic (king : Prop) (year : Prop) (dream : Prop) (famine : Prop) (plenty : Prop) (leader : Prop) : (king → leader) → king → petition rav king year dream ∧ proclamation «rabbi-yochanan-b-napacha» famine plenty leader := by
  unfold petition proclamation at *
  grind

theorem noListInclusion (king : Prop) (year : Prop) (dream : Prop) (famine : Prop) (plenty : Prop) (leader : Prop) : dream → ¬famine → ¬plenty → ¬leader → ¬(petition rav king year dream → proclamation «rabbi-yochanan-b-napacha» famine plenty leader) := by
  unfold petition proclamation at *
  grind

end Talmud.PetitionLists
