import VerifiedTalmud.Catalog

namespace Talmud.AshException
open Catalog

/- SOURCE: Jerusalem Orlah 3:3:3. The house is raised against the
unqualified ashes rule. Johanan distinguishes it by a separate verse.
MODELING: The predicate "special" marks any independently excluded case.
We test a minimal restriction of the generalization. No completeness
claim about actual exceptions or physical properties of ash. -/

variable {α : Type}

def general (via teacher : Person) (idolatry allow : α → Prop) :=
  via = «rabbi-abahu» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  ∀ x, ¬ idolatry x → allow x

def house (asker : Person) (idolatry allow : α → Prop) (h : α) :=
  asker = «rav-hiyya-b-yosef» ∧ ¬ idolatry h ∧ ¬ allow h

def qualified (idolatry special allow : α → Prop) :=
  ∀ x, ¬ idolatry x → ¬ special x → allow x

theorem objection (i a : α → Prop) (x : α) (h : house «rav-hiyya-b-yosef» i a x) :
    ¬ general «rabbi-abahu» «rabbi-yochanan-b-napacha» i a := by
  exact fun g => h.2.2 (g.2.2 x h.2.1)

theorem necessary (i a s : α → Prop) (x : α)
    (h : house «rav-hiyya-b-yosef» i a x) (k : qualified i s a) : s x := by
  exact Classical.byContradiction (fun n => h.2.2 (k x h.2.1 n))

theorem consistent (i : α → Prop) (x : α) (hx : ¬ i x) :
    ∃ a, house «rav-hiyya-b-yosef» i a x ∧ qualified i (fun y => y = x) a ∧
      ∀ y, a y → ¬ i y := by
  exact ⟨fun y => ¬ i y ∧ y ≠ x, ⟨rfl,hx,fun h => h.2 rfl⟩,
    (fun _ hi hn => ⟨hi,hn⟩), fun _ h => h.1⟩

theorem leastExceptions (i a s : α → Prop) :
    qualified i s a ↔ ∀ x, ¬ i x ∧ ¬ a x → s x := by
  unfold qualified
  grind

theorem noExceptionNeeded (i a : α → Prop) :
    general «rabbi-abahu» «rabbi-yochanan-b-napacha» i a ↔
      ¬ ∃ x, house «rav-hiyya-b-yosef» i a x := by
  constructor
  · rintro h ⟨x,k⟩
    exact objection _ _ _ k h
  · intro h
    exact ⟨rfl,rfl,fun x hx => Classical.byContradiction (fun n => h ⟨x,rfl,hx,n⟩)⟩

/- SOURCE: 3:3:2–3. Cahana bar Jeremiah is among the transmitters
of Samuel's statement about dimmed growth. Do not infer a physical
criterion for dimming. Test the proposed simplification that any
two objects classified as changed must receive the same answer. -/

def dimmed (via source : Person) (allow : α → Prop) (x : α) :=
  via = «cahana-b-jeremiah» ∧ source = «shmuel-(amora)» ∧ allow x

theorem differentAnswers (a i : α → Prop) (x h : α)
    (d : dimmed «cahana-b-jeremiah» «shmuel-(amora)» a x)
    (k : house «rav-hiyya-b-yosef» i a h) :
    x ≠ h ∧ ∀ classify : α → Prop, classify x = classify h →
      ¬ ∃ f : Prop → Prop, ∀ y, f (classify y) ↔ a y := by
  constructor
  · intro eq
    exact k.2.2 (eq ▸ d.2.2)
  · rintro classify eq ⟨f,e⟩
    have yes := (e x).mpr d.2.2
    rw [eq] at yes
    exact k.2.2 ((e h).mp yes)

theorem minimalModel (i : α → Prop) (x h : α) (hi : ¬ i h) (xi : ¬ i x) :
    (∃ a, dimmed «cahana-b-jeremiah» «shmuel-(amora)» a x ∧
      house «rav-hiyya-b-yosef» i a h ∧ qualified i (fun y => y = h) a) ↔ x ≠ h := by
  constructor
  · rintro ⟨a,d,k,_⟩
    exact (differentAnswers a i x h d k).1
  · intro different
    exact ⟨fun y => ¬ i y ∧ y ≠ h,⟨rfl,rfl,xi,different⟩,
      ⟨rfl,hi,fun k => k.2 rfl⟩,fun _ n m => ⟨n,m⟩⟩

end Talmud.AshException
