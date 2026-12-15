import VerifiedTalmud.Catalog
/-! 33b:1–3. Fix ten agents and at least one revocation. Compare the two views of partial invalidation before considering procedure. This version shifts the ground to the size of the assembly for rescinding an act performed before ten. -/
namespace Talmud.TwoAccountsOfPartialRevocation
open Catalog

def paragraph1 : List String := ["לא", "בטלה", "כולה", "ואי", "אזלי", "הנך", "כתבי", "ויהבי", "ליכתבו", "וליתבו"]
def paragraph2 : List String := ["רשב\"ג", "סבר", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה", "והנך", "לא", "ידעי", "ואזלי", "וכתבי", "ויהבי", "ושרו", "אשת", "איש", "לעלמא"]
def paragraph3 : List String := ["ואב\"א", "דכולי", "עלמא", "עדות", "שבטלה", "מקצתה", "לא", "בטלה", "כולה", "והכא", "היינו", "טעמא", "דרשב\"ג", "קסבר", "מלתא", "דמתעבדא", "באפי", "עשרה", "צריכא", "בי", "עשרה", "למישלפה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev remaining57 (whole : Bool) (revoked : Nat) := if whole then 0 else 10 - revoked
abbrev sufficient57 (present : Nat) := 10 ≤ present

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 7 = ["רשב\"ג", "סבר", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]) ∧
    (0 < r → (remaining57 true r ≠ remaining57 false r ↔ r < 10)) := by
  refine ⟨by decide, ?_⟩
  simp [remaining57] <;> omega

theorem consequence (missing : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 8 = ["דכולי", "עלמא", "עדות", "שבטלה", "מקצתה", "לא", "בטלה", "כולה"] ∧
     (words.drop 41).take 8 = ["מלתא", "דמתעבדא", "באפי", "עשרה", "צריכא", "בי", "עשרה", "למישלפה"]) ∧
    (sufficient57 (10-missing) ↔ missing = 0) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient57
  omega

end Talmud.TwoAccountsOfPartialRevocation
