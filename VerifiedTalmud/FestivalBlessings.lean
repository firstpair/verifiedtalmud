import VerifiedTalmud.Catalog

namespace Talmud.FestivalBlessings
open Catalog

/- SOURCE: Sukkah 45b:10–12.
MODELING: Compare counts of days with blessings, not the number of recitations per day. Keep the two reports in Yoḥanan’s name distinct and retain only the passages’ seven-day setting. -/

def count (via source : Person) (lulav sukkah : Nat) :=
  (via = «rav-yehudah-b-yechezkel» ∧ source = «shmuel-(amora)» ∧ lulav = 7 ∧ sukkah = 1) ∨
  (source = «rabbi-yochanan-b-napacha» ∧ sukkah = 7 ∧
    ((via = «rabbah-bar-bar-chanah» ∧ lulav = 1) ∨ (via = «ravin» ∧ lulav = 7)))

theorem stable {v l s} (h : count v «rabbi-yochanan-b-napacha» l s) :
    s = 7 ∧ (l = 1 ↔ v = «rabbah-bar-bar-chanah») := by
  have e : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have n : «ravin» ≠ «rabbah-bar-bar-chanah» := by decide
  simp [count,e] at h
  rcases h with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [n]

theorem fourteen {v p l s} (h : count v p l s) :
    l+s = 14 ↔ v = «ravin» := by
  have a : «rav-yehudah-b-yechezkel» ≠ «ravin» := by decide
  have b : «rabbah-bar-bar-chanah» ≠ «ravin» := by decide
  rcases h with ⟨rfl,_,rfl,rfl⟩ | ⟨_,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [a,b]

theorem sameTotal :
    count «rav-yehudah-b-yechezkel» «shmuel-(amora)» 7 1 ∧
    count «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» 1 7 ∧
    7+1 = 1+7 := by
  exact ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩

end Talmud.FestivalBlessings
