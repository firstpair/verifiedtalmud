import VerifiedTalmud.Catalog

namespace Talmud.Vegetables
open Catalog

/- SOURCE: Jerusalem Nedarim 7:1:1–4. The later discussion narrows
the disputed gourd to the Egyptian kind. Scope is what falls under
the words "vegetables" in four settings. It does not assert that the
four legal consequences are identical. -/
inductive Gourd where | egyptian | greek
  deriving DecidableEq
inductive Context where | vow | sale | abandonment | dedication
open Gourd Context

def included (speaker : Option Person) (g : Gourd) :=
  g = greek ∨ (speaker = some Person.akiva ∧ g = egyptian)

def extendsTo (speaker : Option Person) (g : Gourd) : Context → Prop
  | vow | sale | abandonment | dedication => included speaker g

theorem exact_dispute (g : Gourd) (c : Context) :
    (extendsTo (some Person.akiva) g c ∧ ¬ extendsTo none g c) ↔ g = egyptian := by
  cases c <;> cases g <;> simp [extendsTo,included]

theorem joint_scope (s : Option Person) (g : Gourd) :
    (∀ c, extendsTo s g c) ↔ extendsTo s g sale := by
  exact ⟨fun h => h sale, fun h c => by cases c <;> exact h⟩

def localKind (reporter authority : Person) (g : Gourd) :=
  reporter = «rebbi-crispus» ∧ authority = «rabbi-yochanan-b-napacha» ∧ g = greek

theorem local_agreement (g : Gourd)
    (h : localKind «rebbi-crispus» «rabbi-yochanan-b-napacha» g) (c : Context) :
    extendsTo (some Person.akiva) g c ∧ extendsTo none g c := by
  cases c <;> exact ⟨Or.inl h.2.2,Or.inl h.2.2⟩

/- 7:1:2–3. Compare the agent's two replies with the anonymous
meat ruling in the baraita, without assigning it to Akiva himself.
Hebrew 7:1:3 has Yaakov bar Aha. English names Jacob bar Idi. -/
inductive Query where | vegetableGourd | meatFish
open Query

def mentioned : Query → Bool | vegetableGourd | meatFish => true

def evidence (speaker reporter authority : Person) (covered : Query → Bool) :=
  speaker = Person.akiva ∧ reporter = «rabbi-yaakov-b-acha» ∧
  authority = «rabbi-yochanan-b-napacha» ∧
  covered vegetableGourd = true ∧ covered meatFish = false

theorem agent_inconclusive (f : Query → Bool)
    (h : evidence Person.akiva «rabbi-yaakov-b-acha» «rabbi-yochanan-b-napacha» f) :
    ¬ ∃ rule : Bool → Bool, ∀ q, f q = rule (mentioned q) := by
  rintro ⟨rule,k⟩
  have g := h.2.2.2.1
  have m := h.2.2.2.2
  rw [k] at g m
  simp [mentioned] at g m
  grind

/- SOURCE: 7:1:4. A vow on a subordinate item leaves the main
item permitted. Test the two directions separately. -/
def crosses (s : Option Person) (g : Gourd) (fromVegetable : Bool) :=
  fromVegetable = true ∧ included s g

theorem one_way (g : Gourd) :
    (crosses (some Person.akiva) g true ∧ ¬ crosses (some Person.akiva) g false) ∧
    ((crosses none g true ↔ crosses none g false) ↔ g = egyptian) := by
  cases g <;> simp [crosses,included]

/- The qarmal is called a vegetable. The qualification on Bar
Kappara's exemption is anonymous. Assume ordinary prerequisites
of tithing are present once gourds have formed. -/
def qarmal (speaker : Person) (_ : Bool) := speaker = «rebbi-jehudah-b-seradia»
def exempt (speaker : Person) (formed : Bool) := speaker = «bar-kappara» ∧ formed = false

theorem early_exemption (formed : Bool) :
    (qarmal «rebbi-jehudah-b-seradia» formed ∧ exempt «bar-kappara» formed) ↔
    formed = false := by
  simp [qarmal,exempt]

theorem label_insufficient :
    ¬ ∃ f : Prop → Prop, ∀ stage,
      (exempt «bar-kappara» stage ↔ f (qarmal «rebbi-jehudah-b-seradia» stage)) := by
  rintro ⟨f,k⟩
  have h := k true
  have g := k false
  simp [qarmal,exempt] at h g
  exact h g

/- 7:1:5. The four agricultural comparisons do not settle vows.
Being treated as a vegetable differs from bearing an obligation. -/
inductive Topic where | tithe | sabbatical | peah | mixtures | vows
  deriving DecidableEq
open Topic
def taro (first second : Person) (rule : Topic → Bool) :=
  first = «rebbi-isaac-b-haqula» ∧ second = «rabbi-yehoshua-b-levi» ∧
  ∀ t, t ≠ vows → rule t = true

theorem fixed_cases (f g : Topic → Bool)
    (h : taro «rebbi-isaac-b-haqula» «rabbi-yehoshua-b-levi» f)
    (k : taro «rebbi-isaac-b-haqula» «rabbi-yehoshua-b-levi» g) :
    f = g ↔ f vows = g vows := by
  refine ⟨fun e => congrFun e vows, fun v => ?_⟩
  funext t
  by_cases e : t = vows
  · exact e ▸ v
  · exact (h.2.2 _ e).trans (k.2.2 _ e).symm

theorem vows_unresolved (answer : Bool) :
    ∃ f, taro «rebbi-isaac-b-haqula» «rabbi-yehoshua-b-levi» f ∧ f vows = answer := by
  exact ⟨fun t => if t = vows then answer else true,
    ⟨rfl,rfl,fun t h => ite_eq_right h⟩,ite_eq_left rfl⟩

end Talmud.Vegetables
