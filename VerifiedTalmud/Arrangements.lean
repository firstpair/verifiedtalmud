import VerifiedTalmud.Catalog

namespace Talmud.Arrangements
open Catalog

/- SOURCE: Jerusalem Yoma 4:6:1. The two numbers are the ordinary
count and the Day of Atonement count, respectively. -/
def reported (speaker : Person) (ordinary special : Nat) :=
  (speaker = «rabbi-meir» ∧ ordinary = 4 ∧ special = 5) ∨
  (speaker = «rabbi-yose-b-chalafta» ∧ ordinary = 3 ∧ special = 4) ∨
  (speaker = «rabbi-yehudah-b-ilai» ∧ ordinary = 2 ∧ special = 3)

theorem common_increment {p : Person} {m n : Nat} (h : reported p m n) :
    n = m + 1 ∧ 2 ≤ m ∧ m ≤ 4 := by
  unfold reported at h
  omega

theorem fixed_day {p q : Person} {a b c d : Nat}
    (h : reported p a b) (k : reported q c d) (same : a = c ∨ b = d) : p = q := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    first | rfl | omega

theorem ambiguous_count (p q : Person) (n : Nat) :
    ((∃ b, reported p n b) ∧ (∃ c, reported q c n)) ↔
    (p = «rabbi-meir» ∧ q = «rabbi-yose-b-chalafta» ∧ n = 4) ∨
    (p = «rabbi-yose-b-chalafta» ∧ q = «rabbi-yehudah-b-ilai» ∧ n = 3) := by
  constructor
  · rintro ⟨⟨_,h⟩,⟨_,k⟩⟩
    unfold reported at h k
    grind
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact ⟨⟨5,Or.inl ⟨rfl,rfl,rfl⟩⟩, ⟨3,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩⟩
    · exact ⟨⟨4,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩, ⟨2,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩⟩

/- MODELING: 4:6:2–3. Count one main arrangement and one for
incense. The two possible additional ordinary arrangements are
maintenance and the separate disposal of leftovers. Assume one
extra on the Day of Atonement and no other arrangements. -/
def inventory (maintain leftovers special : Bool) : Nat :=
  2 + maintain.toNat + leftovers.toNat + special.toNat

theorem reconstruct (m l : Bool) :
    (reported «rabbi-meir» (inventory m l false) (inventory m l true) ↔
      m = true ∧ l = true) ∧
    (reported «rabbi-yose-b-chalafta» (inventory m l false) (inventory m l true) ↔
      m ≠ l) ∧
    (reported «rabbi-yehudah-b-ilai» (inventory m l false) (inventory m l true) ↔
      m = false ∧ l = false) := by
  cases m <;> cases l <;> unfold reported inventory <;> decide

theorem yose_detail (m l : Bool) (h : l = false) :
    reported «rabbi-yose-b-chalafta» (inventory m l false) (inventory m l true) ↔
    m = true := by
  rw [(reconstruct m l).2.1, h]
  cases m <;> decide

/-- 4:6:3. Model the inference adduced by Yaakov bar Aha in
the name of Shmuel bar Abba, with Mana's appeal to the fifth.
Assume the day in question is also a Sabbath. Keep the bound
on other arrangements explicit. -/
def inference (reporter tannaiticSource : Person) (other : Nat) (separate : Bool) :=
  reporter = «rabbi-yaakov-b-acha» ∧ reported tannaiticSource 4 (other + separate.toNat)

theorem fifth_forces_separate (other : Nat) (separate : Bool)
    (h : inference «rabbi-yaakov-b-acha» «rabbi-meir» other separate) (cap : other ≤ 4) :
    other = 4 ∧ separate = true := by
  have five := (common_increment h.2).1
  cases separate <;> simp_all

theorem bound_necessary (cap : Nat) :
    (∃ other, other ≤ cap ∧ inference «rabbi-yaakov-b-acha» «rabbi-meir» other false) ↔ 5 ≤ cap := by
  constructor
  · rintro ⟨other,h,k⟩
    have five := (common_increment k.2).1
    simp at five
    omega
  · exact fun h => ⟨5,h,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩

/- 4:6:3. The question is whether lack of necessity precludes
a Sabbath exception. The example of new moon witnesses rebuts
the general objection without deciding a different case. -/
inductive Activity where | testimony | separateFire
open Activity

def exchange (asker respondent : Person) (necessary overrides : Activity → Prop) :=
  asker = «rebbi-abun-b-rebbi-hiyya» ∧ respondent = «rav-zera» ∧
  ¬ necessary testimony ∧ overrides testimony

theorem witness_objection (necessary overrides : Activity → Prop)
    (h : exchange «rebbi-abun-b-rebbi-hiyya» «rav-zera» necessary overrides) :
    ¬ ∀ x, overrides x → necessary x :=
  fun rule => h.2.2.1 (rule _ h.2.2.2)

theorem limits_of_analogy (verdict : Prop) :
    ∃ necessary overrides, exchange «rebbi-abun-b-rebbi-hiyya» «rav-zera» necessary overrides ∧
      ¬ necessary separateFire ∧ (overrides separateFire ↔ verdict) := by
  exact ⟨fun _ => False, fun x => x = testimony ∨ verdict,
    ⟨rfl,rfl,id,Or.inl rfl⟩,id,by simp⟩

/- 4:6:4. Two incomplete readings of "coals of fire" each
leave an alternative which the combined phrase excludes. -/
inductive State where | dull | glowing | flame
  deriving DecidableEq
open State

def reading (reporter authority : Person) (coals fire : Bool) (s : State) :=
  reporter = «rabbi-yirmeyah» ∧ authority = «rabbi-pedat» ∧
  (coals = true → s ≠ flame) ∧ (fire = true → s ≠ dull)

theorem both_words (coals fire : Bool) :
    (∀ s, reading «rabbi-yirmeyah» «rabbi-pedat» coals fire s ↔ s = glowing) ↔
    coals = true ∧ fire = true := by
  constructor
  · intro h
    have d := h dull
    have f := h flame
    clear h
    cases coals <;> cases fire <;> simp_all [reading]
  · rintro ⟨rfl,rfl⟩ s
    cases s <;> simp [reading]

/- 4:6:5. The second position is bracketed in both witnesses.
Model only loss of validity through travel, conditional on taking
the bracketed reading. -/
def bread (speaker : Person) (initial travel : Bool) :=
  initial = true ∧ (speaker = «rabbi-yehoshua-b-levi» ∨
    (speaker = «rabbi-yochanan-b-napacha» ∧ travel = false))

theorem travel_gap (initial travel : Bool) :
    (bread «rabbi-yehoshua-b-levi» initial travel ∧
      ¬ bread «rabbi-yochanan-b-napacha» initial travel) ↔
      initial = true ∧ travel = true := by
  cases initial <;> cases travel <;> unfold bread <;> decide

end Talmud.Arrangements
