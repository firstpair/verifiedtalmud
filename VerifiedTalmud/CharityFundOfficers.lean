import VerifiedTalmud.Catalog
/-! 8b:5. Two collect the charity fund and three distribute it. Authority over the community is not given to fewer than two. -/
namespace Talmud.CharityFundOfficers
open Catalog

def words : List String := ["תנו", "רבנן", "קופה", "של", "צדקה", "נגבית", "בשנים", "ומתחלקת", "בשלשה", "נגבית", "בשנים", "שאין", "עושים", "שררות", "על", "הצבור", "פחות", "משנים", "ומתחלקת", "בשלשה", "כדיני", "ממונות"]

theorem textualCase (c d : Nat) :
    ((words.drop 5).take 4 = ["נגבית", "בשנים", "ומתחלקת", "בשלשה"]) ∧
    (c = 2 → d = 3 → d - c = 1 ∧ c < d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Nat) :
    ((words.drop 16).take 2 = ["פחות", "משנים"]) ∧
    (c < 2 → c ≤ 1 ∧ ¬ (2 ≤ c)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CharityFundOfficers
