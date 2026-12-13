import VerifiedTalmud.Catalog

namespace Talmud.TamarTransmission
open Catalog

/- SOURCE: Sotah 10b:6.
MODELING: Keep the three alternative transmissions of the lesson drawn from Tamar separate. The unindexed first intermediary is Rav Zutra bar Tuviyya and is written none. The second authority’s title Hasida is rendered the Pious. -/

def route (subject : Person) (via : Option Person) (origin : Person) :=
  subject=«tamar» ∧ ((via=none ∧ origin=rav) ∨
  (via=some «rabbi-chana-b-bizna» ∧ origin=«rebbi-simeon-the-pious») ∨
  (via=some «rabbi-yochanan-b-napacha» ∧ origin=«shimon-bar-yochai»))

theorem unique (v : Option Person) (a b : Person) (x : route «tamar» v a) (y : route «tamar» v b) :
    a=b := by
  have h : «rabbi-chana-b-bizna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold route at *
  grind

theorem identifies (v : Option Person) (s : Person) (h : route «tamar» v s) :
    (v=some «rabbi-chana-b-bizna» ↔ s=«rebbi-simeon-the-pious») := by
  have a : «rabbi-chana-b-bizna» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : rav ≠ «rebbi-simeon-the-pious» := by decide
  have c : «shimon-bar-yochai» ≠ «rebbi-simeon-the-pious» := by decide
  unfold route at h
  grind

theorem ambiguous :
    ¬∃ a, ∀ v s, route «tamar» v s → s=a := by
  rintro ⟨a,h⟩
  have x := h none rav (by simp [route])
  have y := h (some «rabbi-chana-b-bizna») «rebbi-simeon-the-pious» (by simp [route])
  exact (show rav ≠ «rebbi-simeon-the-pious» by decide) (x.trans y.symm)

end Talmud.TamarTransmission
