import VerifiedTalmud.Catalog
/-! Jerusalem Shabbat 4:2:8. DISPUTE: Rav and Rav Abba bar Hana
on palm branches. MODEL: separate whether tying is required from what
counts as tying. The second key is the local Rav Abba bar Hana alias.
No identification with Hana bar Abba in paragraph 10 is assumed. -/
namespace Talmud.PalmUses
open Catalog

inductive Use | bedding | tent deriving DecidableEq
def requiresTie (p : Person) (u : Use) := p=«rabbah-b-hanah» ∨ (p=«rav» ∧ u=.tent)
def test (reporter speaker : Person) (allTied toolShape : Prop) :=
  reporter=«rabbi-hizkiyah» ∧ ((speaker=«rav» ∧ allTied) ∨ (speaker=«rabbah-b-hanah» ∧ toolShape))

theorem disputed (u : Use) :
    (requiresTie «rabbah-b-hanah» u ∧ ¬requiresTie «rav» u) ↔ u=.bedding := by
  cases u <;> unfold requiresTie <;> decide

theorem common (u : Use) :
    (requiresTie «rav» u ∧ requiresTie «rabbah-b-hanah» u) ↔ u=.tent := by
  cases u <;> unfold requiresTie <;> decide

theorem criteria (a t : Prop) :
    (test «rabbi-hizkiyah» «rav» a t ↔ test «rabbi-hizkiyah» «rabbah-b-hanah» a t) ↔ (a ↔ t) := by
  have h : «rav» ≠ «rabbah-b-hanah» := by decide
  simp [test,h,Ne.symm h]

theorem insufficient :
    requiresTie «rav» .tent ∧ requiresTie «rabbah-b-hanah» .tent ∧
    ¬test «rabbi-hizkiyah» «rav» False True ∧ test «rabbi-hizkiyah» «rabbah-b-hanah» False True := by
  unfold requiresTie test
  decide

theorem conditional (a t : Prop) (implies : a → t) :
    test «rabbi-hizkiyah» «rav» a t → test «rabbi-hizkiyah» «rabbah-b-hanah» a t := by
  have h : «rav» ≠ «rabbah-b-hanah» := by decide
  simpa [test,h,Ne.symm h] using implies

end Talmud.PalmUses
