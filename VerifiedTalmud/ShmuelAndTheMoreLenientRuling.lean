import VerifiedTalmud.Catalog
/-! 18a:9–11. The reconciliation explains Shmuel’s choices before and after hearing a more lenient view. On those two stages the reported authority determines the stage uniquely. Assign smaller ranks to more lenient positions. If the newcomer is more lenient than the original minimum, the new minimum is the newcomer and every earlier candidate is strictly outranked. -/
namespace Talmud.ShmuelAndTheMoreLenientRuling
open Catalog

def paragraph9 : List String := ["איתמר", "ר'", "חייא", "בר", "אסי", "אמר", "רב", "הלכה", "כר'", "יוסי", "ושמואל", "אמר", "הלכה", "כר'", "מאיר"]
def paragraph10 : List String := ["ומי", "אמר", "שמואל", "הכי", "והתניא", "רשב\"ג", "אומר", "ומה", "תלמוד", "לומר", "בהון", "בהון", "שתי", "פעמים", "לומר", "לך", "שהן", "אסורין", "לפניהן", "ולאחריהן", "מותרין", "ואמר", "שמואל", "הלכה", "כרבן", "שמעון", "בן", "גמליאל"]
def paragraph11 : List String := ["מעיקרא", "סבר", "כיון", "דליכא", "תנא", "דמיקל", "כרבי", "מאיר", "אמר", "הלכה", "כרבי", "מאיר", "כיון", "דשמעיה", "לרבן", "שמעון", "דמיקל", "טפי", "אמר", "הלכה", "כרבן", "שמעון", "בן", "גמליאל"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def selected (later : Bool) : Person := if later then «rabban-shimon-b-gamliel-(ii)» else «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["ושמואל"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  if p = «rabbi-meir» then decide ((words.drop 49).take 2 = ["כרבי", "מאיר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 39).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 5 = ["ושמואל", "אמר", "הלכה", "כר'", "מאיר"] ∧
     (words.drop 36).take 7 = ["ואמר", "שמואל", "הלכה", "כרבן", "שמעון", "בן", "גמליאל"] ∧
     (words.drop 55).take 6 = ["כיון", "דשמעיה", "לרבן", "שמעון", "דמיקל", "טפי"]) ∧
    (selected a = selected b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m n : Nat) (old : Nat → Prop) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 43).take 8 = ["מעיקרא", "סבר", "כיון", "דליכא", "תנא", "דמיקל", "כרבי", "מאיר"] ∧
     (words.drop 61).take 6 = ["אמר", "הלכה", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    (n < m → (∀ x, old x → m ≤ x) → min m n = n ∧ ∀ x, old x → n < x) := by
  refine ⟨by decide, ?_⟩
  intro h hm
  constructor
  · omega
  · intro x hx; exact Nat.lt_of_lt_of_le h (hm x hx)

end Talmud.ShmuelAndTheMoreLenientRuling
