import VerifiedTalmud.Catalog
/-! 28b:5–7. Count elapsed days from the first day of the Jubilee, indexed zero. Only the adjacent Sabbatical and Jubilee years are compared. -/
namespace Talmud.ReleaseCoincidence
open Catalog

def words : List String := ["אחד", "יובל", "ואחד", "שביעית", "משמטין", "כאחד", "אלא", "שיובל", "בתחילתו", "והשמטה", "בסופה"]

def release (p : Person) (start length : Nat) := if p = «rav-nahman-b-yitzhak» then start + length else start
def onset (p : Person) (first : Nat) := if p = «rabbi-yishmael-b-yohanan-b-berokah» then first else first+9
theorem boundary (s n j : Nat) : release «rav-nahman-b-yitzhak» s n = onset «rabbi-yishmael-b-yohanan-b-berokah» j ↔ j = s+n := by
  simp [release,onset,eq_comm]
theorem horn (s n : Nat) :
    release «rav-nahman-b-yitzhak» s n < onset «rabbi-yishmael-b-yohanan-b-berokah» (s+n)+9 ∧ words[8]? = some "בתחילתו" ∧
    words[10]? = some "בסופה" := by simp [release,onset,words]

end Talmud.ReleaseCoincidence
