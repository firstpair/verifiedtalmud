import VerifiedTalmud.Catalog
/-! 49b:19–20. Assume present insolvency. The first explanation tests the son’s holdings when the father undertook the obligation. The alternative treats the father’s undertaking for his son as sufficient independent of initial assets. -/
namespace Talmud.WhyTheFatherUndertakesPayment
open Catalog

def paragraph19 : List String := ["איבעית", "אימא", "בדהוו", "ליה", "ואישתדוף"]
def paragraph20 : List String := ["ואיבעית", "אימא", "כל", "לגבי", "בריה", "שעבודי", "משעבד", "נפשיה"]

def words : List String := paragraph19 ++ paragraph20
abbrev committed (familyRule initiallySolvent : Bool) := initiallySolvent || familyRule

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["איבעית", "אימא", "בדהוו", "ליה", "ואישתדוף"]) ∧
    (committed false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 5).take 8 = ["ואיבעית", "אימא", "כל", "לגבי", "בריה", "שעבודי", "משעבד", "נפשיה"]) ∧
    (committed true s ≠ committed false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhyTheFatherUndertakesPayment
