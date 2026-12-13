import VerifiedTalmud.Catalog
/-! Bava Batra 91a:16. SOURCE: time assigned to Khuta, then Karddu.
DISPUTE: Rav Dimi reverses the allocation. A teaching attributed to Rav
through Rav Hanan bar Rava supplies the first pair. No historical claim. -/
namespace Talmud.TwoCities
open Catalog

def allocation : List String := ["עשר", "שנים", "נחבש", "אברהם", "אבינו", "שלש", "בכותא", "ושבע", "בקרדו", "ורב", "דימי", "מנהרדעא", "מתני", "איפכא"]

def durations (via authority subject : Person) (k c : Nat) : Prop :=
  subject = «abraham» ∧ ((via = «rav-hanan-b-rabbah» ∧ authority = «rav» ∧ k = 3 ∧ c = 7) ∨
                    (via = «rav-dimi-of-nehardea» ∧ authority = «rav-dimi-of-nehardea» ∧ k = 7 ∧ c = 3))

def readings (k c : Nat) := durations «rav-hanan-b-rabbah» «rav» «abraham» k c ∨ durations «rav-dimi-of-nehardea» «rav-dimi-of-nehardea» «abraham» k c

theorem reverse (k c : Nat) :
    durations «rav-hanan-b-rabbah» «rav» «abraham» k c ↔ durations «rav-dimi-of-nehardea» «rav-dimi-of-nehardea» «abraham» c k := by
  simp +decide [durations, and_comm]

theorem invariant (k c : Nat) (h : readings k c) : k + c = 10 := by
  simp +decide [readings, durations] at h
  omega

theorem recover (k c : Nat) :
    (durations «rav-hanan-b-rabbah» «rav» «abraham» k c ∨ durations «rav-dimi-of-nehardea» «rav-dimi-of-nehardea» «abraham» k c) ↔
    k+c = 10 ∧ (k+4=c ∨ c+4=k) := by
  simp +decide [durations]
  omega

theorem ambiguous (k c : Nat) (h : durations «rav-hanan-b-rabbah» «rav» «abraham» k c) :
    ∃ k' c', durations «rav-dimi-of-nehardea» «rav-dimi-of-nehardea» «abraham» k' c' ∧ k'+c'=k+c ∧ k' ≠ k := by
  refine ⟨c,k,(reverse k c).mp h,Nat.add_comm ..,?_⟩
  simp +decide [durations] at h
  omega

theorem identify (k c : Nat) (h : readings k c) :
    durations «rav-dimi-of-nehardea» «rav-dimi-of-nehardea» «abraham» k c ↔ c < k := by
  simp +decide [readings,durations] at *
  omega

theorem bothBounds (m : Nat) :
    (∀ k c, (durations «rav-hanan-b-rabbah» «rav» «abraham» k c ∨ durations «rav-dimi-of-nehardea» «rav-dimi-of-nehardea» «abraham» k c) → k ≤ m) ↔ 7 ≤ m := by
  constructor
  · exact fun h => h 7 3 (by simp +decide [durations])
  · intro hm k c h
    simp +decide [durations] at h
    omega

theorem weighted (a b : Nat) (k c : Nat) (h : durations «rav-hanan-b-rabbah» «rav» «abraham» k c) :
    k*a+c*b = c*a+k*b ↔ a=b := by
  simp +decide [durations] at h
  obtain ⟨rfl,rfl⟩ := h
  omega

end Talmud.TwoCities
