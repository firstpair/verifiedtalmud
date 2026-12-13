import VerifiedTalmud.Catalog
/-! Taanit 2b:9,12–16 and 3a:1,3–7. MODEL: test the proposed
identification of mention and libation by counting inclusive days.
The eighth day is a separate one-day candidate for Rabbi Yehoshua.
The final answer separates the institutions. No generation is stated
for ben Beteira. Use the index key for this local occurrence. -/
namespace Talmud.LibationSpan
open Catalog

def beginOn (p : Person) (start : Nat) :=
  (p = «rabbi-yehudah-b-betera-(i)» ∧ start = 2) ∨
  (p = «rabbi-akiva» ∧ start = 6) ∨
  (p = «rabbi-yehoshua-b-hananyah» ∧ start = 8)
def length (a b : Nat) := b+1-a
def initial (p : Person) (n : Nat) :=
  ∃ a, beginOn p a ∧ n = length a (max 7 a)

theorem candidates (p : Person) (n : Nat) :
    initial p n ↔
    (p = «rabbi-yehudah-b-betera-(i)» ∧ n = 6) ∨ (p = «rabbi-akiva» ∧ n = 2) ∨
      (p = «rabbi-yehoshua-b-hananyah» ∧ n = 1) := by
  constructor
  · rintro ⟨a,h,rfl⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [length]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨2,.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨6,.inr (.inl ⟨rfl,rfl⟩),rfl⟩
    · exact ⟨8,.inr (.inr ⟨rfl,rfl⟩),rfl⟩

theorem fails (p : Person) : ¬ initial p 7 := by simp [candidates]

theorem allusion (a b d : Nat) (h : beginOn «rabbi-yehudah-b-betera-(i)» a)
    (k : beginOn «rabbi-akiva» b) : (a ≤ d ∧ d < b) ↔ 2 ≤ d ∧ d ≤ 5 := by
  simp [beginOn,show «rabbi-yehudah-b-betera-(i)» ≠ «rabbi-akiva» by decide,
    show «rabbi-akiva» ≠ «rabbi-yehudah-b-betera-(i)» by decide,
    show «rabbi-yehudah-b-betera-(i)» ≠ «rabbi-yehoshua-b-hananyah» by decide,
    show «rabbi-akiva» ≠ «rabbi-yehoshua-b-hananyah» by decide] at h k
  omega

theorem salvage (p : Person) (a b : Nat) (h : beginOn p a) (hb : b ≤ 8) :
    length a b = 7 ↔ p = «rabbi-yehudah-b-betera-(i)» ∧ b = 8 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [length,show «rabbi-akiva» ≠ «rabbi-yehudah-b-betera-(i)» by decide,
      show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-yehudah-b-betera-(i)» by decide] <;> omega

def alluded (d : Nat) := d = 2 ∨ d = 6 ∨ d = 7
theorem symmetry (a b : Nat) (x : alluded a) (y : alluded b) :
    length a b ≤ 6 ∧ (length a b = 6 ↔ a = 2 ∧ b = 7) := by
  unfold length; unfold alluded at *; omega

theorem shifted (a b d : Nat) (h : beginOn «rabbi-yehudah-b-betera-(i)» a)
    (hb : b ≤ 8) (n : length a b = 7) :
    (¬ ((a ≤ d ∧ d ≤ b) ↔ (1 ≤ d ∧ d ≤ 7))) ↔ d = 1 ∨ d = 8 := by
  have := (salvage _ a b h hb).mp n
  unfold length at n; omega

def fromSinai (sage origin : Person) (a b : Nat) :=
  sage = «nehunya-valley-beit-hortan» ∧ origin = «moses» ∧ a = 1 ∧ b = 7

theorem separated (a b n : Nat)
    (h : fromSinai «nehunya-valley-beit-hortan» «moses» a b)
    (k : beginOn «rabbi-yehoshua-b-hananyah» n) :
    length a b = 7 ∧ n = b+1 ∧ ∀ d, a ≤ d → d ≤ b → d < n := by
  simp [beginOn,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-yehudah-b-betera-(i)» by decide,
    show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» by decide] at k
  rcases h with ⟨_,_,rfl,rfl⟩
  exact ⟨rfl,by omega,fun _ _ _ => by omega⟩

theorem full_seven (a b : Nat) (ha : 1 ≤ a) (hb : b ≤ 7) :
    length a b = 7 ↔ fromSinai «nehunya-valley-beit-hortan» «moses» a b := by
  simp [fromSinai,length]; omega
end Talmud.LibationSpan
