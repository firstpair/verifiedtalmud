import VerifiedTalmud.Catalog
/-! Taanit 28a:13–17. DISPUTE: family identifications behind the wood dates.
MODEL: distinct transmissions of Yose assign the Joab identification to
one date each. Combining them would require a repeated family entry. -/
namespace Talmud.WoodFamilies
open Catalog

inductive Group where | pahat | adin deriving DecidableEq
open Group

def ascribed (speaker : Person) (g : Group) (house : Person) :=
  (speaker = «rabbi-meir» ∧ g = pahat ∧ house = «king-david») ∨
  (speaker = «rabbi-yehudah-b-ilai» ∧ g = adin ∧ house = «king-david») ∨
  (speaker = «rabbi-yose-b-chalafta» ∧ house = «yoav»)

def strand (selected g : Group) (house : Person) :=
  selected = g ∧ ascribed «rabbi-yose-b-chalafta» g house

theorem difference (h : Person) : ascribed «rabbi-meir» pahat h ↔ h = «king-david» := by
  have a : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [ascribed,a]

theorem combined (g : Group) : ascribed «rabbi-yose-b-chalafta» g «yoav» :=
  .inr (.inr ⟨rfl,rfl⟩)

theorem collision : ascribed «rabbi-yose-b-chalafta» pahat «yoav» ∧ ascribed «rabbi-yose-b-chalafta» adin «yoav» :=
  ⟨combined _, combined _⟩

theorem noRepeat (s : Group) : ¬(strand s pahat «yoav» ∧ strand s adin «yoav») := by
  rintro ⟨a,b⟩
  have e := a.1.symm.trans b.1
  cases e

theorem retained (g : Group) : ∃ s, strand s g «yoav» := ⟨g,rfl,combined g⟩

end Talmud.WoodFamilies
