import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 2a:3–9,15–19.
MODEL: Distinguish a necessary speech threshold from the other conditions
of liability. Compare two reports without settling precedence. Separately
test the mistaken identification case with a fixed eligible population.
-/

namespace Talmud.CourtSpeech
open Catalog

inductive Speech | theoretical | permitted | instructed
  deriving DecidableEq

/-- false = the first report, true = the alternate. -/
abbrev complete (speaker : Person) (alternate : Bool) (s : Speech) : Prop :=
  s = .instructed ∨ (s = .permitted ∧
    ((speaker = «shmuel-(amora)» ∧ alternate = false) ∨
    (speaker = «rav-dimi-of-nehardea» ∧ alternate = true)))

theorem swapped (b : Bool) (s : Speech) :
    complete «shmuel-(amora)» b s ↔ complete «rav-dimi-of-nehardea» (!b) s := by
  cases b <;> cases s <;> decide

theorem soleDifference (b : Bool) (s : Speech) :
    (¬ (complete «shmuel-(amora)» b s ↔ complete «rav-dimi-of-nehardea» b s)) ↔
    s = .permitted := by
  cases b <;> cases s <;> decide

theorem safeReading (s : Speech) :
    (∀ b, complete «shmuel-(amora)» b s ∧ complete «rav-dimi-of-nehardea» b s) ↔
      s = .instructed := by
  cases s <;> decide

/-- Does the report fit the practical instruction test cited by Abaye? -/
def supports (advocate speaker : Person) (alt : Bool) : Prop :=
  advocate = «abaye» ∧ ∀ s, complete speaker alt s ↔ s = .instructed

theorem stableArgument (b : Bool) :
    (supports «abaye» «shmuel-(amora)» b ↔ b = true) ∧
    (supports «abaye» «rav-dimi-of-nehardea» b ↔ b = false) := by
  cases b <;> simp [supports,complete,«shmuel-(amora)»,«rav-dimi-of-nehardea»] <;>
    exact ⟨.permitted,by simp⟩

/-- Two possible information states. A person who continues to rely on
    the mistaken ruling stops only when both errors are corrected. -/
def corrects (interpreter teacher : Person) (identified withdrawn : Bool) : Prop :=
  interpreter = «rav-pappa» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
    identified = true ∧ withdrawn = true

theorem pivotalInformation (i : Bool) :
    (corrects «rav-pappa» «rabbi-yochanan-b-napacha» i true ∧
    ¬ corrects «rav-pappa» «rabbi-yochanan-b-napacha» i false) ↔ i = true := by
  simp [corrects]

/-- Count only the court-based error. The mistaken identity subgroup is
    inside the electorate but cannot enlarge this numerator. -/
def commonError (interpreter teacher : Person) (rely mixed population : Nat) : Prop :=
  interpreter = «rava» ∧ teacher = «rav» ∧
  rely + mixed ≤ population ∧ 2*rely > population

theorem splitMajority (r m n : Nat) (h : r+m ≤ n) :
    (2*(r+m) > n ∧ ¬ commonError «rava» «rav» r m n) ↔
    r ≤ n/2 ∧ n/2 < r+m := by
  simp [commonError,h]
  omega

theorem shiftRequired (r m n k : Nat) (hk : k ≤ m) (h : r + m ≤ n) :
    commonError «rava» «rav» (r+k) (m-k) n ↔ n/2 + 1 - r ≤ k := by
  simp [commonError]
  omega

theorem allActed (n : Nat) (hn : 2 ≤ n) :
    ∃ r m, 0 < r ∧ 0 < m ∧ r + m = n ∧ ¬ commonError «rava» «rav» r m n ∧
      commonError «rava» «rav» (r+1) (m-1) n := by
  refine ⟨n/2,n-n/2,?_⟩
  simp [commonError]
  omega

theorem durable (r m n k : Nat) (h : commonError «rava» «rav» r m n)
    (hk : k ≤ r) :
    commonError «rava» «rav» (r-k) (m+k) n ↔ k < r - n/2 := by
  simp [commonError] at h ⊢
  omega

end Talmud.CourtSpeech
