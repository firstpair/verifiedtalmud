import VerifiedTalmud.Catalog
/-! 49b:11. In a group of three the leader is needed for the quorum and says let us bless. With three others the leader can address them as a quorum. The arithmetic concerns quorum size alone. It does not prescribe the wording for larger groups. -/
namespace Talmud.CountingTheLeaderInZimmun
open Catalog

def words : List String := ["מתני׳", "כיצד", "מזמנין", "בשלשה", "אומר", "נברך", "בשלשה", "והוא", "אומר", "ברכו"]

abbrev independent338 (total : Nat) := 3 ≤ total - 1

theorem textualCase  :
    ((words.drop 3).take 7 = ["בשלשה", "אומר", "נברך", "בשלשה", "והוא", "אומר", "ברכו"]) ∧
    (¬ independent338 3 ∧ independent338 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 6).take 4 = ["בשלשה", "והוא", "אומר", "ברכו"]) ∧
    (independent338 n ↔ 4 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold independent338
  omega

end Talmud.CountingTheLeaderInZimmun
