import VerifiedTalmud.Catalog
/-! Zevachim 116a:20–26. SOURCE: three explanations of what Jethro heard.
MODEL: an event must precede arrival to explain it. Earlier news may still
motivate a later arrival. No choice between the chronological traditions. -/
namespace Talmud.JethroNews
open Catalog

inductive News where | sea | battle | sinai deriving DecidableEq
open News
def report (p traveler : Person) (n : News) :=
  traveler = «yitro» ∧ ((p = «rabbi-yehoshua-b-hananyah» ∧ n = battle) ∨ (p = «rabbi-elazar-hamodai» ∧ n = sinai) ∨
    (p = «rabbi-eliezer-b-hyrcanus» ∧ n = sea))
def fits (p traveler : Person) (before : Bool) :=
  ∃ n, report p traveler n ∧ (n = sinai → before = false)

theorem timing (b : Bool) : fits «rabbi-elazar-hamodai» «yitro» b ↔ b = false := by
  have h : «rabbi-elazar-hamodai» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have k : «rabbi-elazar-hamodai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [fits,report,h,k]

theorem battleOpen (b : Bool) : fits «rabbi-yehoshua-b-hananyah» «yitro» b :=
  ⟨battle,⟨rfl,.inl ⟨rfl,rfl⟩⟩,fun e => nomatch e⟩

theorem seaOpen (b : Bool) : fits «rabbi-eliezer-b-hyrcanus» «yitro» b :=
  ⟨sea,⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,fun e => nomatch e⟩

theorem excluded : fits «rabbi-eliezer-b-hyrcanus» «yitro» true ∧ ¬fits «rabbi-elazar-hamodai» «yitro» true := by
  rw [timing]
  exact ⟨seaOpen _,by decide⟩

theorem later : fits «rabbi-yehoshua-b-hananyah» «yitro» false ∧ fits «rabbi-elazar-hamodai» «yitro» false ∧ fits «rabbi-eliezer-b-hyrcanus» «yitro» false :=
  ⟨battleOpen _,(timing _).mpr rfl,seaOpen _⟩

end Talmud.JethroNews
