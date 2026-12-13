import VerifiedTalmud.Catalog
/-! 25a:3–5. DISTINCTION Compare the three moving enclosures. The sealed pottery proposal is distinct and governed by the teaching on sacred contents. -/
namespace Talmud.EnclosuresToJudea
open Catalog

inductive Enclosure where | box | chest | cabinet | sealed deriving DecidableEq
def protects (p : Person) (e : Enclosure) := p = «rabbi-yose-b-yehudah» ∧ e ≠ .sealed

theorem distinguish (e : Enclosure) :
    (protects «rabbi-yose-b-yehudah» e ∧ ¬ protects «rabi» e) ↔ e = .box ∨ e = .chest ∨ e = .cabinet := by
  cases e <;> simp [protects,show «rabi» ≠ «rabbi-yose-b-yehudah» by decide]

theorem blocked : ¬ ∃ e, protects «rabi» e ∧ protects «rabbi-yose-b-yehudah» e := by
  simp [protects,show «rabi» ≠ «rabbi-yose-b-yehudah» by decide]

end Talmud.EnclosuresToJudea
