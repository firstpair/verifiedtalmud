import VerifiedTalmud.Catalog

namespace Talmud.CasketReports
open Catalog

/- SOURCE: Jerusalem Moed Katan 1:5:4.
MODELING: Mana's instruction to Hillel separates mourning from
becoming ritually impure. Compare two classification rules without
assuming that every consequence follows from one status flag.
The unqualified Yose is left without a patronymic. -/

inductive Transfer where | stone | wood | individual deriving DecidableEq

def strict (teacher : Person) (c : Transfer) := teacher = «rav-aha» ∧ c ≠ .stone
def narrow (c : Transfer) := c = .individual

theorem locus (c : Transfer) :
    (strict «rav-aha» c ∧ ¬ narrow c) ↔ c = .wood := by
  cases c <;> simp [strict,narrow]

def split (recipient : Person) (c : Transfer) (mourn incur : Prop) :=
  recipient = «rebbi-hillel-from-kifra» ∧
    (mourn ↔ strict «rav-aha» c) ∧ (incur ↔ narrow c)

theorem separateFlags (c : Transfer) :
    (∃ flag, split «rebbi-hillel-from-kifra» c flag flag) ↔ c ≠ .wood := by
  constructor
  · rintro ⟨f,_,a,b⟩ rfl
    have e : Transfer.wood = .individual := b.mp (a.mpr ⟨rfl,by decide⟩)
    cases e
  · intro h
    refine ⟨narrow c,rfl,?_,Iff.rfl⟩
    cases c <;> simp_all [strict,narrow]

theorem reconstruct (m i : Prop) :
    (∃ c, split «rebbi-hillel-from-kifra» c m i) ↔ (i → m) := by
  constructor
  · rintro ⟨c,_,a,b⟩ k
    have h := b.mp k
    unfold narrow at h
    subst c
    exact a.mpr ⟨rfl,by decide⟩
  · intro h
    by_cases k : i
    · exact ⟨.individual,by simp [split,strict,narrow,k,h k]⟩
    by_cases j : m
    · exact ⟨.wood,by simp [split,strict,narrow,k,j]⟩
    · exact ⟨.stone,by simp [split,strict,narrow,k,j]⟩

theorem uniqueTransfer (x y : Transfer) (m i : Prop)
    (a : split «rebbi-hillel-from-kifra» x m i) (b : split «rebbi-hillel-from-kifra» y m i) :
    x = y := by
  cases x <;> cases y <;> simp_all [split,strict,narrow]

end Talmud.CasketReports
