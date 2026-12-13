import VerifiedTalmud.Catalog
/-! Sanhedrin 93a:7. Compare three tannaitic readings of the
fate of the three companions. The sages’ reading invokes the address
to Joshua the high priest. Use the catalog’s collective name for the three. -/
namespace Talmud.FurnaceCompanions
open Catalog

inductive View where | individual (p : Person) | sages
inductive End where | eye | spittle | family
def account (v : View) (p : Person) (e : End) :=
  p = «chananiah-mishael-and-azariah» ∧ ((v = .individual «rabbi-eliezer-b-hyrcanus» ∧ e = .eye) ∨
  (v = .individual «rabbi-yehoshua-b-hananyah» ∧ e = .spittle) ∨ (v = .sages ∧ e = .family))
def fellows (a b : Person) := a = «joshua-the-high-priest» ∧ b = «chananiah-mishael-and-azariah»
theorem family (v : View) : account v «chananiah-mishael-and-azariah» .family ↔ v = .sages := by simp [account]
theorem roles (p : Person) : fellows «joshua-the-high-priest» p ↔ account .sages p .family := by simp [fellows,account]
theorem different (e : End) : ¬(account (.individual «rabbi-eliezer-b-hyrcanus») «chananiah-mishael-and-azariah» e ∧
    account (.individual «rabbi-yehoshua-b-hananyah») «chananiah-mishael-and-azariah» e) := by
  simp [account, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» by decide, show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  grind
theorem notAddressee (v : View) (e : End) : ¬account v «joshua-the-high-priest» e := by
  simp [account,show «joshua-the-high-priest» ≠ «chananiah-mishael-and-azariah» by decide]

end Talmud.FurnaceCompanions
