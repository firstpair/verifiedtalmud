import VerifiedTalmud.Catalog
/-! Jerusalem Shabbat 4:2:10. SOURCE: three clusters of agreement
followed by the unpaired colleagues. MODEL: the names in the closing
recapitulation, including Hana bar Abba in this order. A body is one
participant. Agreement means equality of a value, not identity of people.
No disagreement is inferred merely from separate grouping. -/
namespace Talmud.SabbathGroups
open Catalog

inductive Participant
  | sage : Person → Participant
  | sepphoris | colleagues
  deriving DecidableEq
open Participant

def grouped {α : Type} (f : Participant → α) :=
  (f (.sage «rav-hana-b-abba»)=f (.sage «rabbi-yochanan-b-napacha») ∧ f (.sage «rabbi-yochanan-b-napacha»)=f (.sage «rabbi-yonatan»)) ∧
  (f (.sage «rav»)=f (.sage «rav-zera») ∧ f (.sage «rav-zera»)=f (.sage «rabbi-yishmael-b-yose»)) ∧
  (f .sepphoris=f (.sage «rebbi-yossi-b-shaul») ∧ f (.sage «rebbi-yossi-b-shaul»)=f (.sage «rebbi-halaphta-b-shal»))

theorem pair {α : Type} (f : Participant → α) (h : grouped f) :
    f (.sage «rav-hana-b-abba»)=f (.sage «rabbi-yonatan») ∧ f (.sage «rabbi-yochanan-b-napacha»)=f (.sage «rabbi-yonatan») ∧ «rabbi-yochanan-b-napacha» ≠ «rabbi-yonatan» :=
  ⟨h.1.1.trans h.1.2,h.1.2,by decide⟩

theorem closure {α : Type} (f : Participant → α) (h : grouped f) :
    f (.sage «rav»)=f (.sage «rabbi-yishmael-b-yose») ∧ f .sepphoris=f (.sage «rebbi-halaphta-b-shal») :=
  ⟨h.2.1.1.trans h.2.1.2,h.2.2.1.trans h.2.2.2⟩

def assign {α : Type} (a b c d : α) : Participant → α
  | .colleagues => d
  | .sepphoris => c
  | .sage p => if p=«rav-hana-b-abba» ∨ p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-yonatan» then a
               else if p=«rav» ∨ p=«rav-zera» ∨ p=«rabbi-yishmael-b-yose» then b else c

theorem free {α : Type} (a b c d : α) :
    ∃ f : Participant → α, grouped f ∧ f (.sage «rabbi-yochanan-b-napacha»)=a ∧ f (.sage «rav»)=b ∧
      f (.sage «rebbi-yossi-b-shaul»)=c ∧ f .colleagues=d := by
  refine ⟨assign a b c d,?_⟩
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem unpaired {α : Type} (f : Participant → α) (a : α) (h : grouped f) :
    ∃ g, grouped g ∧ g .colleagues=a ∧ g .sepphoris=f .sepphoris ∧
      ∀ p, g (.sage p)=f (.sage p) := by
  refine ⟨fun x => if x=.colleagues then a else f x,?_,rfl,rfl,fun _ => rfl⟩
  exact h

theorem noForcedDissent : ∃ f : Participant → Nat, grouped f ∧
    f (.sage «rav»)=f (.sage «rabbi-yochanan-b-napacha») ∧ f .sepphoris=f .colleagues := by
  exact ⟨fun _ => 0,by simp [grouped]⟩

end Talmud.SabbathGroups
