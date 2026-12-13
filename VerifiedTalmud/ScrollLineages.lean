import VerifiedTalmud.Catalog
import VerifiedTalmud.WoodGifts
/-! Jerusalem Taanit 4:2:13. A selection of reported descents
in the Jerusalem scroll. These are reports about ancestry, not immediate
father links or historical identifications established by Lean. -/
namespace Talmud.ScrollLineages
open Catalog

def scroll : List String := ["בֶּן", "יָצַף", "מִן", "דְּאָסָף.", "בֶּן", "צִיצִּית", "הַכֶּסֶת", "מִן", "דְּאַבְנֵר."]

def descent (p q : Person) :=
  (p = «ben-yasaf» ∧ q = «asaph-son-of-berachiah») ∨ (p = «tsitsit-hakesset» ∧ q = «abner») ∨
  (p = «rabbi-yose-b-chalafta» ∧ q = «jonadab-the-son-of-rechab») ∨ (p = «rabbi-nehemiyah» ∧ q = «nehemiah»)
theorem unique (p a b : Person) (h : descent p a) (g : descent p b) : a=b := by
  have : ([«ben-yasaf»,«tsitsit-hakesset»,«rabbi-yose-b-chalafta»,«rabbi-nehemiyah»] : List Person).Nodup := by decide
  simp [List.nodup_cons] at this
  unfold descent at *
  grind
theorem asaph (p : Person) : descent p «asaph-son-of-berachiah» ↔ p = «ben-yasaf» := by
  simp [descent,show «asaph-son-of-berachiah» ≠ «abner» by decide,show «asaph-son-of-berachiah» ≠ «jonadab-the-son-of-rechab» by decide,show «asaph-son-of-berachiah» ≠ «nehemiah» by decide]
theorem different (a : Person) : ¬(descent «ben-yasaf» a ∧ descent «tsitsit-hakesset» a) := by
  rintro ⟨h,g⟩
  have := unique _ _ _ h ((asaph _).mpr rfl)
  rw [this,asaph] at g
  exact (show «tsitsit-hakesset» ≠ «ben-yasaf» by decide) g
theorem family (a : Person) (h : descent «rabbi-yose-b-chalafta» a) : WoodGifts.duty a 7 := by
  rw [unique _ _ «jonadab-the-son-of-rechab» h (by simp [descent])]
  simp [WoodGifts.duty]

end Talmud.ScrollLineages
