import VerifiedTalmud.Catalog
/-! Jerusalem Sanhedrin 2:3:7. The printed forms at the join are
Salma and Salmon. Parameterize the referent of Salma. The relation
contains only the four stated father links and no inferred marriage link. -/
namespace Talmud.SalmaBridge
open Catalog

def wording : List String := ["וְנַחְשׁוֹן", "הוֹלִיד", "אֶת", "שַׂלְמָה.", "וְשַׂלְמוֹן", "הוֹלִיד", "אֶת", "בּוֹעַז"]

def father (salma a b : Person) :=
  (a = «ram» ∧ b = «amminadab») ∨ (a = «amminadab» ∧ b = «nachshon-ben-aminadav») ∨
  (a = «nachshon-ben-aminadav» ∧ b = salma) ∨ (a = «salmon» ∧ b = «boaz»)
def path (s : Person) := ∃ a b c,
  father s «ram» a ∧ father s a b ∧ father s b c ∧ father s c «boaz»
theorem spellings : wording[3]? ≠ wording[4]? ∧ wording[1]? = wording[5]? := by decide
theorem middle (s p : Person) : father s «nachshon-ben-aminadav» p ↔ p=s := by
  simp [father,show «nachshon-ben-aminadav» ≠ «ram» by decide,show «nachshon-ben-aminadav» ≠ «amminadab» by decide,show «nachshon-ben-aminadav» ≠ «salmon» by decide]
theorem bridge (s : Person) (distinct : s ≠ «boaz») :
    (∃ x, father s «nachshon-ben-aminadav» x ∧ father s x «boaz») ↔ s = «salmon» := by
  simp only [middle,exists_eq_left]
  simp [father,show «boaz» ≠ «amminadab» by decide,show «boaz» ≠ «nachshon-ben-aminadav» by decide,
    show «boaz» ≠ s from Ne.symm distinct]
theorem chain (s : Person) (distinct : s ≠ «boaz») : path s ↔ s = «salmon» := by
  have first (a : Person) : father s «ram» a ↔ a = «amminadab» := by
    simp [father,show «ram» ≠ «amminadab» by decide,show «ram» ≠ «nachshon-ben-aminadav» by decide,show «ram» ≠ «salmon» by decide]
  have second (a : Person) : father s «amminadab» a ↔ a = «nachshon-ben-aminadav» := by
    simp [father,show «amminadab» ≠ «ram» by decide,show «amminadab» ≠ «nachshon-ben-aminadav» by decide,show «amminadab» ≠ «salmon» by decide]
  constructor
  · rintro ⟨a,b,c,h,g,j,k⟩
    rw [(first a).mp h] at g
    rw [(second b).mp g] at j
    exact (bridge s distinct).mp ⟨c,j,k⟩
  · intro eq
    obtain ⟨c,j,k⟩ := (bridge s distinct).mpr eq
    exact ⟨«amminadab»,«nachshon-ben-aminadav»,c,(first _).mpr rfl,(second _).mpr rfl,j,k⟩

end Talmud.SalmaBridge
