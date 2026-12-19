import VerifiedTalmud.Catalog
/-! 15b:2–3. Two. The mixed multitude. -/
namespace Talmud.TwoQuailComplaints
open Catalog

def paragraph2 : List String := ["שנים", "בשליו", "ראשון", "ובשליו", "שני", "בשליו", "ראשון", "{שמות", "ט״ז:ג׳", "}", "בשבתכם", "על", "סיר", "הבשר"]
def paragraph3 : List String := ["בשליו", "שני", "(במדבר", "יא,", "ד)", "והאספסוף", "אשר", "בקרבו"]

def words : List String := paragraph2 ++ paragraph3
abbrev complaints3506 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["שנים", "בשליו", "ראשון", "ובשליו", "שני"]) ∧
    (complaints3506 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["והאספסוף", "אשר", "בקרבו"]) ∧
    (complaints3506 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoQuailComplaints
