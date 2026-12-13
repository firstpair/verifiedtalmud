import VerifiedTalmud.Catalog

namespace Talmud.Statues
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Avodah Zarah 3:1–4 and 4:1.
A verdict of true means prohibited. An unknown fact is a distinct
evidentiary state. The underlying facts differ across the passages. -/
inductive Evidence where
  | yes | no | unknown
  deriving DecidableEq

def infer (defaultValue : Bool) : Evidence → Bool
  | .yes => true
  | .no => false
  | .unknown => defaultValue

def royal (p : Option Person) (e : Evidence) : Bool :=
  infer (decide (p = some «rabbi-meir»)) e

def restored (p : Person) (e : Evidence) : Bool :=
  infer (decide (p = «rabbi-yochanan-b-napacha»)) e

theorem royal_dispute (e : Evidence) :
    royal (some «rabbi-meir») e ≠ royal none e ↔ e = .unknown := by
  cases e <;> decide

theorem matching_defaults (e : Evidence) :
    (royal (some «rabbi-meir») e, royal none e) =
    (restored «rabbi-yochanan-b-napacha» e, restored «rabbi-shimon-b-lakish» e) := by
  cases e <;> decide

/-- 3:2:4, 4:1:7. Apply the inference from location only when
there is no explicit evidence about restoration. -/
def location (p : Person) (inPlace : Bool) (e : Evidence) : Evidence :=
  if p = «rebbi-yudan-the-father-of-rebbi-mattaniah1» ∧ inPlace ∧ e = .unknown
  then .yes else e

theorem remaining_dispute (inPlace : Bool) (e : Evidence) :
    let updated := location «rebbi-yudan-the-father-of-rebbi-mattaniah1» inPlace e
    restored «rabbi-yochanan-b-napacha» updated ≠
      restored «rabbi-shimon-b-lakish» updated ↔
      e = .unknown ∧ inPlace = false := by
  cases e <;> cases inPlace <;> decide

theorem one_way_update (e : Evidence) :
    let updated := location «rebbi-yudan-the-father-of-rebbi-mattaniah1» true e
    restored «rabbi-yochanan-b-napacha» updated =
      restored «rabbi-yochanan-b-napacha» e ∧
    (restored «rabbi-shimon-b-lakish» updated ≠
      restored «rabbi-shimon-b-lakish» e ↔ e = .unknown) := by
  cases e <;> decide

/-! 3:1:21. The status of the pen case is left undecided. -/
inductive Item where
  | basket | shoes | rags | papyrus | pen | penCase

def honor (p : Person) (openCase : Bool) (item : Item) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then
    match item with
    | .papyrus | .pen => true
    | .penCase => openCase
    | _ => false
  else false

theorem invariant_items (i : Item) :
    (∀ a b, honor «rabban-shimon-b-gamliel-(ii)» a i =
      honor «rabban-shimon-b-gamliel-(ii)» b i) ↔ i ≠ .penCase := by
  constructor
  · intro h hi
    subst i
    exact absurd (h true false) (by decide)
  · intro h a b
    cases i <;> simp_all [honor]

/-! 3:3:1,4. Here the question is whether worship is established.
The vessel classification only matters when that is unknown. -/
def vessel (p : Person) (honored : Bool) (worship : Evidence) : Bool :=
  infer (decide (p = «rabban-shimon-b-gamliel-(ii)») && honored) worship

def cup (reporter : Person) (e : Evidence) : Bool :=
  vessel «rabban-shimon-b-gamliel-(ii)» (decide (reporter ≠ «rebbi-crispus»)) e

theorem cup_and_honor (e : Evidence) :
    (cup «rebbi-crispus» e = true ↔ e = .yes) ∧
    (cup «rebbi-crispus» e ≠ vessel «rabban-shimon-b-gamliel-(ii)» true e ↔
      e = .unknown) := by
  cases e <;> decide

/-- 3:3:3. Same components, reversed direction of support. -/
def arrangement (p : Person) (cupSupports : Bool) : Prop :=
  p = «shmuel-(amora)» ∧ cupSupports = true

def inventory : Bool → Nat × Nat
  | true => (1,1)
  | false => (1,1)

theorem inventory_fails :
    ¬ ∃ f : Nat × Nat → Prop, ∀ direction,
      arrangement «shmuel-(amora)» direction ↔ f (inventory direction) := by
  rintro ⟨f,h⟩
  have bad := (h false).mpr ((h true).mp ⟨rfl,rfl⟩)
  exact Bool.false_ne_true bad.2

/-! 3:4:1–2. The two local explanations for a deferred reply do
not deny that the question is about the bath. -/
inductive Motive where
  | custom | steam

def delay (speaker asker respondent : Person) (localQuestion : Bool) (why : Motive) : Prop :=
  asker = «proclos-b-ploslos» ∧ respondent = «rabban-gamliel» ∧
    localQuestion = true ∧
    ((speaker = «rebbi-yudan-the-father-of-rebbi-mattaniah1» ∧ why = .custom) ∨
     (speaker = «rebbi-samuel-b-eudaimon» ∧ why = .steam))

theorem same_question (a b : Bool) (x y : Motive)
    (one : delay «rebbi-yudan-the-father-of-rebbi-mattaniah1» «proclos-b-ploslos»
      «rabban-gamliel» a x)
    (two : delay «rebbi-samuel-b-eudaimon» «proclos-b-ploslos» «rabban-gamliel» b y) :
    a = b ∧ a = true ∧ x ≠ y := by
  simp [delay, «rebbi-yudan-the-father-of-rebbi-mattaniah1», «rebbi-samuel-b-eudaimon»]
    at one two
  simp [one,two]

/-- The Bath of Aphrodite and Baal Peor witness opposing statuses
despite conduct that looks disrespectful in both cases. -/
inductive Setting where
  | bath | peor

def counterexample (transmitter source : Person) (s : Setting) : Prop :=
  transmitter = «rav-zera» ∧ source = «rabbi-yehoshua-b-levi» ∧ s = .peor

def criterion (respondent : Person) (treatedAsDivine : Prop) : Prop :=
  respondent = «rabban-gamliel» ∧ treatedAsDivine

def apparentDisrespect : Setting → Bool
  | .bath | .peor => true

theorem surface_conduct_fails :
    ¬ ∃ f : Bool → Prop, ∀ s,
      criterion «rabban-gamliel»
        (counterexample «rav-zera» «rabbi-yehoshua-b-levi» s) ↔ f (apparentDisrespect s) := by
  rintro ⟨f,h⟩
  have bad := (h .bath).mpr ((h .peor).mp ⟨rfl,rfl,rfl,rfl⟩)
  exact nomatch bad.2.2.2

/-! 3:1:11. Each of three named speakers gives a different verse.
The paragraph never pairs a name with a specific verse. -/
inductive Verse where
  | prayer | joy | bounty
  deriving DecidableEq

def possible (p q r : Person) (x y z : Verse) : Prop :=
  p = «zavdi-b-levi» ∧ q = «rebbi-yose-b-petrus» ∧ r = «rabbi-yehoshua-b-levi» ∧
    x ≠ y ∧ y ≠ z ∧ x ≠ z

theorem every_assignment_open (v : Verse) :
    (∃ a b, possible «zavdi-b-levi» «rebbi-yose-b-petrus» «rabbi-yehoshua-b-levi» v a b) ∧
    (∃ a b, possible «zavdi-b-levi» «rebbi-yose-b-petrus» «rabbi-yehoshua-b-levi» a v b) ∧
    (∃ a b, possible «zavdi-b-levi» «rebbi-yose-b-petrus» «rabbi-yehoshua-b-levi» a b v) := by
  have arrange : ∃ a b, v ≠ a ∧ a ≠ b ∧ v ≠ b := by
    cases v
    · exact ⟨.joy,.bounty,by decide⟩
    · exact ⟨.prayer,.bounty,by decide⟩
    · exact ⟨.joy,.prayer,by decide⟩
  obtain ⟨a,b,h,j,k⟩ := arrange
  exact ⟨⟨a,b,rfl,rfl,rfl,h,j,k⟩, ⟨a,b,rfl,rfl,rfl,h.symm,k,j⟩,
    ⟨a,b,rfl,rfl,rfl,j,k.symm,h.symm⟩⟩

theorem two_fix_third (x y z w : Verse)
    (a : possible «zavdi-b-levi» «rebbi-yose-b-petrus» «rabbi-yehoshua-b-levi» x y z)
    (b : possible «zavdi-b-levi» «rebbi-yose-b-petrus» «rabbi-yehoshua-b-levi» x y w) :
    z = w := by
  unfold possible at a b
  grind [cases Verse]

end Talmud.Statues
