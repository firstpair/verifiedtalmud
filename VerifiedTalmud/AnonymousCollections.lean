import VerifiedTalmud.Catalog

namespace Talmud.AnonymousCollections
open Catalog

/- SOURCE: Sanhedrin 86a:3.
MODELING: Yohanan's four correspondences concern attribution of an anonymous view. Keep the common Akiva alignment separate from the local attribution. No inference of literal authorship. -/

inductive Collection where | mishnah | tosefta | sifra | sifrei

def aligns (reporter : Person) (collection : Collection) (view school : Person) := reporter = «rabbi-yochanan-b-napacha» ∧ school = Person.akiva ∧ ((collection = .mishnah ∧ view = «rabbi-meir») ∨ (collection = .tosefta ∧ view = «rabbi-nehemiyah») ∨ (collection = .sifra ∧ view = «rabbi-yehudah-b-ilai») ∨ (collection = .sifrei ∧ view = «shimon-bar-yochai»))

theorem excludingAnOpposedReading (view : Person) (school : Person) : aligns «rabbi-yochanan-b-napacha» .sifrei view school → view = «shimon-bar-yochai» ∧ school = Person.akiva := by
  unfold aligns at *
  grind

theorem sharedLineageUnderdeterminesCollection  : aligns «rabbi-yochanan-b-napacha» .sifra «rabbi-yehudah-b-ilai» Person.akiva ∧ aligns «rabbi-yochanan-b-napacha» .tosefta «rabbi-nehemiyah» Person.akiva ∧ ¬aligns «rabbi-yochanan-b-napacha» .tosefta «rabbi-yehudah-b-ilai» Person.akiva := by
  unfold aligns
  simp [show «rabbi-nehemiyah» ≠ «rabbi-yehudah-b-ilai» by decide, show «rabbi-yehudah-b-ilai» ≠ «rabbi-nehemiyah» by decide]

end Talmud.AnonymousCollections
