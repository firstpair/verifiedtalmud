import VerifiedTalmud.Catalog
/-! 110b:17–19. Use the lower local monetary value as the stated leniency. Exchanging the places of marriage and divorce never changes this assessment, whereas an origin rule changes it whenever local values differ. Assume the obligation is assessed in the marriage currency under the alternative rule. This exceeds the lesser amount exactly when that currency has higher value than the collection currency. -/
namespace Talmud.RabbahAndTheTwoCurrencyTests
open Catalog

def paragraph17 : List String := ["קתני", "נשא", "אשה", "בארץ", "ישראל", "וגרשה", "בקפוטקיא", "נותן", "לה", "ממעות", "ארץ", "ישראל", "אלמא", "בתר", "שיעבודא", "אזלינן", "אימא", "סיפא", "נשא", "אשה", "בקפוטקיא", "וגרשה", "בארץ", "ישראל", "נותן", "לה", "ממעות", "ארץ", "ישראל", "אלמא", "בתר", "גוביינא", "אזלינן"]
def paragraph18 : List String := ["אמר", "רבה", "מקולי", "כתובה", "שנו", "כאן", "קסבר", "כתובה", "דרבנן:"]
def paragraph19 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "נותן", "לה", "ממעות", "קפוטקיא:", "קסבר", "כתובה", "דאורייתא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
def lower (obligation collection : Nat) := min obligation collection

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 34).take 1 = ["רבה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 42).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 3 = ["בתר", "שיעבודא", "אזלינן"] ∧
     (words.drop 30).take 3 = ["בתר", "גוביינא", "אזלינן"] ∧
     (words.drop 35).take 4 = ["מקולי", "כתובה", "שנו", "כאן"]) ∧
    (lower a b = lower b a ∧ (lower a b = a ∧ lower b a = b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  unfold lower; omega

theorem consequence (a b : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 5 = ["נותן", "לה", "ממעות", "ארץ", "ישראל"] ∧
     (words.drop 47).take 4 = ["נותן", "לה", "ממעות", "קפוטקיא:"]) ∧
    (lower a b < a ↔ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold lower; omega

end Talmud.RabbahAndTheTwoCurrencyTests
