import VerifiedTalmud.Catalog

/-! Kiddushin 31a:8–10, Avodah Zarah 23b:11–24a:3,
Jerusalem Peah 1:1:22 and Kiddushin 1:7:6.
MODEL: distinguish lost profit and a later asking price from successive
bids on a stone. Do not assume the Jerusalem transaction closed at 100,
or convert the heifer's weight in gold into a price in dinars. -/
namespace Talmud.Dama
open Catalog

inductive Telling where | merchandise | stones | alternate
  deriving DecidableEq
open Telling

def loss : Telling → Nat
  | merchandise | stones => 600000
  | alternate => 800000

def itemStones (t : Telling) := t ≠ merchandise

def laterRequest (seller : Person) (t : Telling) (amount : Nat) :=
  seller = «dama-b-netinah» ∧ itemStones t ∧ amount = loss t

theorem permissible_amounts (n : Nat) :
    (∃ t, laterRequest «dama-b-netinah» t n) ↔ n = 600000 ∨ n = 800000 := by
  constructor
  · rintro ⟨t,_,_,rfl⟩
    cases t <;> decide
  · rintro (rfl|rfl)
    · exact ⟨stones,rfl,by unfold itemStones; decide,rfl⟩
    · exact ⟨alternate,rfl,by unfold itemStones; decide,rfl⟩

theorem recover_reading (a b : Telling) (n : Nat)
    (x : laterRequest «dama-b-netinah» a n)
    (y : laterRequest «dama-b-netinah» b n) : a = b := by
  simp only [laterRequest,itemStones] at *
  cases a <;> cases b <;> simp [loss] at * <;> omega

theorem no_item_from_amount :
    ¬ ∃ f : Nat → Prop, ∀ t, f (loss t) ↔ itemStones t := by
  rintro ⟨f,h⟩
  exact (h merchandise).mp ((h stones).mpr (by unfold itemStones; decide)) rfl

theorem robust_bound (cap : Nat) :
    (∀ t n, laterRequest «dama-b-netinah» t n → n ≤ cap) ↔ 800000 ≤ cap := by
  constructor
  · exact fun h => h alternate 800000 ⟨rfl,by unfold itemStones; decide,rfl⟩
  · intro h t n e
    have := (permissible_amounts n).mp ⟨t,e⟩
    omega

theorem cannot_settle (cap : Nat) :
    ((∃ t n, laterRequest «dama-b-netinah» t n ∧ n ≤ cap) ∧
     (∃ t n, laterRequest «dama-b-netinah» t n ∧ cap < n)) ↔
    600000 ≤ cap ∧ cap < 800000 := by
  constructor
  · rintro ⟨⟨t,n,e,h⟩,⟨u,m,f,k⟩⟩
    have a := (permissible_amounts n).mp ⟨t,e⟩
    have b := (permissible_amounts m).mp ⟨u,f⟩
    omega
  · rintro ⟨h,k⟩
    exact ⟨⟨stones,600000,⟨rfl,by unfold itemStones; decide,rfl⟩,h⟩,
      alternate,800000,⟨rfl,by unfold itemStones; decide,rfl⟩,k⟩

-- Jerusalem: compare the raised bids to the agreed amount.
def bid (seller : Person) (n : Nat) :=
  seller = «dama-b-netinah» ∧ (n = 100 ∨ n = 200 ∨ n = 1000)

def noPremium (seller : Person) (n : Nat) := bid seller n ∧ n ≤ 100

theorem original_only (n : Nat) :
    noPremium «dama-b-netinah» n ↔ n = 100 := by
  simp [noPremium,bid]
  omega

theorem increments (n : Nat) (h : bid «dama-b-netinah» n) :
    (¬ noPremium «dama-b-netinah» n) ↔ n - 100 = 100 ∨ n - 100 = 900 := by
  simp [noPremium,bid] at *
  omega

theorem timing (a b c : Nat) (x : bid «dama-b-netinah» a)
    (y : bid «dama-b-netinah» b) (z : bid «dama-b-netinah» c) (u : a < b) (v : b < c) :
    b = 2*a ∧ c = 5*b ∧ c-a = 9*a := by
  simp [bid] at *
  omega

-- Refusal of the last figure is weaker than refusal of all increases.
theorem last_alone :
    ∃ n, bid «dama-b-netinah» n ∧ n ≠ 1000 ∧ ¬ noPremium «dama-b-netinah» n :=
  ⟨200,⟨rfl,.inr (.inl rfl)⟩,by decide,fun h => (by decide : ¬ 200 ≤ 100) h.2⟩

end Talmud.Dama
