import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions

namespace Talmud.TempleArtisans
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Yoma 2:4:1 and 3:8–9.
The capacity and pay arguments use only the reported quantities.
An interpretive alternative is not taken as an independent event. -/

def staff (p : Person) (n : Nat) : Prop :=
  p = «rabbi-yonah» ∧ 9 ≤ n ∧ n ≤ 12

def spouts (p : Person) (later : Bool) : Nat :=
  if p = «ben-qatin» ∧ later then 12 else 2

def fits (p : Person) (later : Bool) (n turns : Nat) : Prop :=
  n ≤ spouts p later * turns

theorem peak_capacity (k : Nat) :
    (∀ n, staff «rabbi-yonah» n → n ≤ k) ↔ spouts «ben-qatin» true ≤ k := by
  simp [staff,spouts]
  constructor
  · intro h
    exact h 12 (by decide) (by decide)
  · intro h n a b
    omega

theorem turns_needed (n k : Nat) (eligible : staff «rabbi-yonah» n) :
    (fits «ben-qatin» true n k ↔ 1 ≤ k) ∧
    (fits «ben-qatin» false n k ↔ if n ≤ 10 then 5 ≤ k else 6 ≤ k) := by
  unfold staff at eligible
  simp [fits,spouts]
  split <;> omega

/-! 3:8:1,7,9. The type of the golden furnishing is disputed,
whereas the bronze doors have competing explanations for retention. -/
inductive Object where
  | handles | lamp | basin | doors
  deriving DecidableEq

def described (p : Person) (lampReading : Bool) (item : Object) : Prop :=
  (p = «munbaz» ∧ item = .handles) ∨
  (p = «queen-helena» ∧ item = (if lampReading then .lamp else .basin)) ∨
  (p = «nikanor» ∧ item = .doors)

def matchesTranslation (translator : Person) (item : Object) : Prop :=
  translator = «aquilas» ∧ item = .lamp

theorem lexical_choice (r : Bool) :
    (∃ i, described «queen-helena» r i ∧ matchesTranslation «aquilas» i) ↔ r = true := by
  cases r <;> simp [described,matchesTranslation,«queen-helena»,«munbaz»,«nikanor»]

def gold (i : Object) : Prop := i ≠ .doors

theorem material_alone (r : Bool) :
    (∃ a b, described «munbaz» r a ∧ described «queen-helena» r b ∧
       a ≠ b ∧ gold a ∧ gold b) ∧
    (∀ c, described «nikanor» r c → ¬ gold c) := by
  cases r
  · exact ⟨⟨.handles,.basin,.inl ⟨rfl,rfl⟩,.inr (.inl ⟨rfl,rfl⟩),
        by simp [gold]⟩, by simp [described,gold,«nikanor»,«queen-helena»,«munbaz»]⟩
  · exact ⟨⟨.handles,.lamp,.inl ⟨rfl,rfl⟩,.inr (.inl ⟨rfl,rfl⟩),
        by simp [gold]⟩, by simp [described,gold,«nikanor»,«queen-helena»,«munbaz»]⟩

/-! 3:9:2. Only the bread makers' wages are stated in full. -/
def pay (p : Option Person) (old new : Nat) : Prop :=
  (p = none ∧ old = 12 ∧ new = 24) ∨
  (p = some «rabbi-yehudah-b-ilai» ∧ old = 24 ∧ new = 48)

theorem pay_invariant (p : Option Person) (old new : Nat) (h : pay p old new) :
    new = 2*old ∧ new-old = old ∧ (p = some «rabbi-yehudah-b-ilai» ↔ 24 < new) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

theorem twenty_four_ambiguous (p : Option Person) (n m : Nat) (h : pay p n m) :
    (n = 24 ↔ p = some «rabbi-yehudah-b-ilai») ∧ (m = 24 ↔ p = none) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

theorem budget_divide (b : Nat) :
    ((∃ n m, pay none n m ∧ m ≤ b) ∧
     ¬ ∃ n m, pay (some «rabbi-yehudah-b-ilai») n m ∧ m ≤ b) ↔
    24 ≤ b ∧ b < 48 := by
  simp [pay]
  intro h
  constructor
  · rintro ⟨n,m,⟨_,rfl⟩,b⟩
    exact b
  · intro h24
    exact ⟨12,24,⟨rfl,rfl⟩,h24⟩

/-! 3:9:1,4–6. Distinguish the initial list, having an explanation,
and the later instruction on how to speak of the incense family.
The two families are collectives. -/
inductive Artisan where
  | breadHouse | incenseHouse | singer (p : Person) | scribe (p : Person)

def named : Artisan → Prop
  | .breadHouse | .incenseHouse => True
  | .singer p => p = «hugras-b-levi»
  | .scribe p => p = «ben-qamsar»

def explained : Artisan → Prop
  | .scribe _ => False
  | a => named a

theorem exception (a : Artisan) (h : named a) :
    ¬ explained a ↔ a = .scribe «ben-qamsar» := by
  cases a <;> simp_all [named,explained]

theorem list_insufficient :
    ¬ ∃ f : Prop → Prop, (explained (.singer «hugras-b-levi») ↔ f (named (.singer «hugras-b-levi»))) ∧
      (explained (.scribe «ben-qamsar») ↔ f (named (.scribe «ben-qamsar»))) := by
  rintro ⟨f,a,b⟩
  simp [explained,named] at a b
  exact b a

inductive Request where
  | showHerb | keepScroll

def received (recipient hearer : Person) (r : Request) (granted : Prop) : Prop :=
  hearer = «rabbi-akiva» ∧
  ((recipient = «simeon-b-lagos» ∧ r = .showHerb ∧ ¬ granted) ∨
   (recipient = «rabbi-yohanan-b-nuri» ∧ r = .keepScroll ∧ granted))

theorem different_disclosures (p : Person) (r : Request) (g : Prop)
    (h : received p «rabbi-akiva» r g) :
    (g ↔ p = «rabbi-yohanan-b-nuri») ∧ (¬ g ↔ p = «simeon-b-lagos») ∧
     (g ↔ r = .keepScroll) := by
  rcases h.2 with ⟨rfl,rfl,cond⟩|⟨rfl,rfl,cond⟩ <;>
    simp [cond,«rabbi-yohanan-b-nuri»,«simeon-b-lagos»]

theorem no_uniform_secrecy :
    ¬ ∃ policy : Prop, ∀ p r g, (p = «simeon-b-lagos» ∨ p = «rabbi-yohanan-b-nuri») →
       received p «rabbi-akiva» r g → (g ↔ policy) := by
  rintro ⟨policy,h⟩
  have refused := h «simeon-b-lagos» .showHerb False (.inl rfl) ⟨rfl,.inl ⟨rfl,rfl,id⟩⟩
  have given := h «rabbi-yohanan-b-nuri» .keepScroll True (.inr rfl) ⟨rfl,.inr ⟨rfl,rfl,trivial⟩⟩
  exact refused.mpr (given.mp trivial)

end Talmud.TempleArtisans
