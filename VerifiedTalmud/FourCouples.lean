import VerifiedTalmud.Catalog
/-! Sotah 13a:7–8. SOURCE: the interpretation of Kiriath Arba through four
pairs. MODEL: the list is ordered as in the passage. Capacity of eight is
a separate hypothesis for testing an additional claim. -/
namespace Talmud.FourCouples
open Catalog

def couples : List (Person × Person) :=
  [(«adam»,«eve»),(«abraham»,«sarah»),(«isaac»,«rebecca»),(«jacob»,«leah»)]
def occupants := couples.flatMap fun x => [x.1,x.2]

theorem distinct : occupants.Nodup ∧ occupants.length = 8 := by decide

theorem lastPair (p : Person) : («jacob»,p) ∈ couples ↔ p = «leah» := by
  have a : «jacob» ≠ «adam» := by decide
  have b : «jacob» ≠ «abraham» := by decide
  have c : «jacob» ≠ «isaac» := by decide
  simp [couples,a,b,c]

theorem outsideList : «esau» ∉ occupants ∧ «jacob» ∈ occupants := by decide

theorem addClaim (p : Person) (h : p ∉ occupants) :
    (p :: occupants).Nodup ∧ 8 < (p :: occupants).length := by
  exact ⟨List.nodup_cons.mpr ⟨h,distinct.1⟩, by simp [distinct.2]⟩

theorem limit : («esau» :: occupants).Nodup ∧ 8 < («esau» :: occupants).length :=
  addClaim _ outsideList.1

end Talmud.FourCouples
