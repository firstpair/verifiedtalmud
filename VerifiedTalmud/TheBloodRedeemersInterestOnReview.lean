import VerifiedTalmud.Catalog
/-! 33b:1–2. Model the disputed proposal to reopen only for a pure benefit. A cost to someone else is its sole additional barrier. Under that premise even a favorable claim fails the proposed test. The Gemara objects to this result and also questions the repeated wording. -/
namespace Talmud.TheBloodRedeemersInterestOnReview
open Catalog

def paragraph1 : List String := ["ואין", "מחזירין", "לחובה", "מחזירין", "לזכות", "זכות", "גרידתא", "ואין", "מחזירין", "לחובה", "לזכות", "שהיא", "חובה"]
def paragraph2 : List String := ["חובתיה", "דמאן", "הא", "לא", "קשיא", "חובתיה", "דגואל", "הדם", "משום", "חובתיה", "דגואל", "הדם", "קטלינן", "ליה", "להאי", "ועוד", "מאי", "בין", "בין", "קשיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev proposed223 (favorable cost : Bool) := favorable && !cost

theorem textualCase (c : Bool) :
    ((words.drop 3).take 4 = ["מחזירין", "לזכות", "זכות", "גרידתא"] ∧
     (words.drop 10).take 3 = ["לזכות", "שהיא", "חובה"]) ∧
    (proposed223 true c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    ((words.drop 18).take 3 = ["חובתיה", "דגואל", "הדם"] ∧
     (words.drop 28).take 5 = ["ועוד", "מאי", "בין", "בין", "קשיא"]) ∧
    (proposed223 f true = false ∧ proposed223 true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheBloodRedeemersInterestOnReview
