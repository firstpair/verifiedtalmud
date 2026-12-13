import VerifiedTalmud.Catalog
/-! 2:6:7. The first position excludes the koy when wild and domestic stock are both dedicated. Rabbi includes it. Count designated animals in a mixed herd. Do not apply the ruling on dedication to other contexts. -/
namespace Talmud.KoyDedication
open Catalog

inductive Animal | wild | domestic | koy deriving DecidableEq
open Animal
def onlyKnown (herd : List Animal) := (herd.filter (· != koy)).length
def includes (p : Person) (herd : List Animal) :=
  if p = «rabi» then herd.length else onlyKnown herd
theorem difference (h : List Animal) : includes «rabi» h = onlyKnown h + h.count koy := by
  simp only [includes,ite_true,onlyKnown]
  induction h with
  | nil => simp
  | cons a t ih => cases a <;> simp <;> omega
theorem coincide (h : List Animal) : includes «rabi» h = onlyKnown h ↔ koy ∉ h := by
  rw [difference]; simp [List.count_eq_zero]
theorem join (a b : List Animal) :
    includes «rabi» (a ++ b) - onlyKnown (a ++ b) =
    (includes «rabi» a - onlyKnown a) + (includes «rabi» b - onlyKnown b) := by
  simp [difference,List.count_append]

end Talmud.KoyDedication
