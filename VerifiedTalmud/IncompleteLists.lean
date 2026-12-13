import VerifiedTalmud.Catalog

namespace Talmud.IncompleteLists
open Catalog

/- SOURCE: Jerusalem Yevamot 9:1:1–2, 1:1:1,18 and 8:1:15.
Three different arguments about catalogs: extra cases, a proposal
excluded by a unanimity condition, and the force of אף ("also").
MODELING: Abstract categories, not biographies or family histories.
The first two extra examples of 9:1:2 supply the counterexamples.
Ignore the disputed third formulation and the variant text of 9:1:3.
The question about a sixteenth case is not a ruling by Resh Lakish.
The third example concerns appearance at the festival alone. -/

variable {α : Type}

def extra (asker respondent : Person) (listed fits : α → Prop) :=
  asker = «rebbi-niha-b-sava» ∧ respondent = «rabbi-yonah» ∧
  ∃ x y, x ≠ y ∧ fits x ∧ fits y ∧ ¬ listed x ∧ ¬ listed y

def exhaustive (listed fits : α → Prop) := ∀ x, fits x → listed x

theorem anotherMissing (l f : α → Prop)
    (h : extra «rebbi-niha-b-sava» «rabbi-yonah» l f) (z : α) :
    ¬ exhaustive (fun x => l x ∨ x = z) f := by
  obtain ⟨_,_,x,y,ne,hx,hy,nx,ny⟩ := h
  intro k
  exact ne (((k x hx).resolve_left nx).trans ((k y hy).resolve_left ny).symm)

theorem everyRepair (l f supplement : α → Prop)
    (h : extra «rebbi-niha-b-sava» «rabbi-yonah» l f)
    (full : exhaustive (fun x => l x ∨ supplement x) f) :
    ∃ x y, x ≠ y ∧ supplement x ∧ supplement y := by
  obtain ⟨_,_,x,y,ne,hx,hy,nx,ny⟩ := h
  exact ⟨x,y,ne,(full x hx).resolve_left nx,(full y hy).resolve_left ny⟩

-- Do not equate incompleteness with the presence of a wrong example.
theorem soundButIncomplete (l f : α → Prop)
    (h : extra «rebbi-niha-b-sava» «rabbi-yonah» l f) (sound : ∀ x, l x → f x) :
    ¬ exhaustive l f ∧ ∀ x, f x ↔ l x ∨ (f x ∧ ¬ l x) := by
  obtain ⟨_,_,x,_,_,hx,_,nx,_⟩ := h
  exact ⟨fun k => nx (k x hx), fun x => by have := sound x; grind⟩

-- The additional candidate receives exactly one place if appended.
def proposal (via asker : Person) (xs : List α) (z : α) :=
  via = «isaac-b-the-isatis-grower» ∧ asker = «rabbi-shimon-b-lakish» ∧
  xs.length = 15 ∧ z ∉ xs

def screen (questioner : Person) (agreed : α → Prop) (xs : List α) :=
  questioner = «rebbi-jacob-the-southerner» ∧ ∀ x ∈ xs, agreed x

theorem candidate (xs : List α) (z : α)
    (asked : proposal «isaac-b-the-isatis-grower» «rabbi-shimon-b-lakish» xs z)
    (agreed : α → Prop) (base : screen «rebbi-jacob-the-southerner» agreed xs) :
    (xs ++ [z]).length = 16 ∧
    (screen «rebbi-jacob-the-southerner» agreed (xs ++ [z]) ↔ agreed z) := by
  constructor
  · simp [asked.2.2.1]
  · constructor
    · intro h
      exact h.2 z (by simp)
    · intro hz
      refine ⟨rfl,fun x hx => ?_⟩
      simp at hx
      rcases hx with h | rfl
      · exact base.2 x h
      · exact hz

theorem narrowerThanOneView (xs : List α) (z : α)
    (asked : proposal «isaac-b-the-isatis-grower» «rabbi-shimon-b-lakish» xs z)
    (majority dissent : α → Prop)
    (base : screen «rebbi-jacob-the-southerner» (fun x => majority x ∧ dissent x) xs)
    (yes : majority z) (no : ¬ dissent z) :
    (∀ x ∈ xs ++ [z], majority x) ∧
    ¬ screen «rebbi-jacob-the-southerner» (fun x => majority x ∧ dissent x) (xs ++ [z]) := by
  constructor
  · intro x hx
    simp at hx
    rcases hx with h | rfl
    · exact (base.2 x h).1
    · exact yes
  · exact fun h => no (((candidate xs z asked _ base).2.mp h).2)

-- The addition to the list of exemptions from appearance.
def also (via teacher : Person) (prior accepted : α → Prop) (z : α) :=
  via = «yohanan-b-dahavai» ∧ teacher = «rabbi-yehudah-b-ilai» ∧
  (∀ x, prior x → accepted x) ∧ accepted z

theorem guaranteed (prior : α → Prop) (z x : α) :
    (∀ result, also «yohanan-b-dahavai» «rabbi-yehudah-b-ilai» prior result z → result x)
      ↔ prior x ∨ x = z := by
  constructor
  · intro h
    exact h (fun i => prior i ∨ i = z) ⟨rfl,rfl,fun _ hp => .inl hp,.inr rfl⟩
  · rintro (h|rfl) result hr
    · exact hr.2.2.1 x h
    · exact hr.2.2.2

theorem noExhaustion (prior : α → Prop) (z x : α) (fresh : ¬ prior x) (other : x ≠ z) :
    ∃ r s, also «yohanan-b-dahavai» «rabbi-yehudah-b-ilai» prior r z ∧
      also «yohanan-b-dahavai» «rabbi-yehudah-b-ilai» prior s z ∧ ¬ r x ∧ s x := by
  refine ⟨fun i => prior i ∨ i = z, fun _ => True,
    ⟨rfl,rfl,fun _ hp => .inl hp,.inr rfl⟩, ⟨rfl,rfl,fun _ _ => trivial,trivial⟩,?_,trivial⟩
  exact fun h => h.elim fresh other

end Talmud.IncompleteLists
