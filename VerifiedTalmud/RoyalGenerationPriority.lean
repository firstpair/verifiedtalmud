import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 11a:2. Rabbi Yehoshua ben Korḥa juxtaposes a one-night lead and a four-generation lead.
MODEL: Test extrapolation from this reward example. Even assuming a nondecreasing relation between nights and generations and no gain at zero, the later rate is unspecified.
-/
namespace Talmud.RoyalGenerationPriority
open Catalog

def test (v : Person) (gain : Nat → Nat) := v=«rabbi-yehoshua-b-korha» ∧ gain 0=0 ∧ gain 1=4 ∧ ∀ a b, a≤b → gain a≤gain b

def attribution2 : List String := ["א\"ר", "חייא", "בר", "אבין", "א\"ר", "יהושע", "בן", "קרחה", "לעולם", "יקדים", "אדם", "לדבר", "מצוה", "שבשכר", "לילה", "אחת", "שקדמה", "בכירה", "לצעירה", "זכתה", "וקדמתה", "ארבע", "דורות", "למלכות"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((attribution2.drop 1).take 3 = ["חייא", "בר", "אבין"]) else
  false

theorem criterion (g : Nat → Nat) (_h : test «rabbi-yehoshua-b-korha» g) (n : Nat) :
    (participant «rav-hiyya-b-avin» = true) ∧
    (4≤g n ↔ 0<n) := by
  refine ⟨by decide, ?_⟩
  rcases _h with ⟨_,zero,one,inc⟩
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    have x : n=0 := by omega
    rw [x,zero] at h
    omega
  · intro h
    rw [←one]
    exact inc 1 n h

theorem boundary (n : Nat) (_h : 1<n) :
    (participant «rav-hiyya-b-avin» = true) ∧
    (∃ g h : Nat → Nat, test «rabbi-yehoshua-b-korha» g ∧ test «rabbi-yehoshua-b-korha» h ∧ g n<h n) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun i => if i=0 then 0 else 4,fun i => 4*i,?_,?_,?_⟩
  · simp [test] <;> grind
  · simp [test] <;> grind
  · simp <;> grind

end Talmud.RoyalGenerationPriority
