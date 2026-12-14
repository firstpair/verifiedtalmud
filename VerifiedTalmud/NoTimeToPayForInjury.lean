import VerifiedTalmud.Catalog
/-! 91a:21–22. The first flag records that the act caused a monetary loss, the second that the payment is for humiliation. For humiliation, which causes no monetary loss, time is given, as Rabbi Akiva gave in the mishna. -/
namespace Talmud.NoTimeToPayForInjury
open Catalog

def paragraph21 : List String := ["ומעשה", "באחד", "שפרע", "ראש", "האשה", "[וכו']:", "ומי", "יהבינן", "זמן", "והאמר", "רבי", "חנינא", "אין", "נותנין", "זמן", "לחבלות"]
def paragraph22 : List String := ["כי", "לא", "יהבינן", "ליה", "זמן", "לחבלה", "דחסריה", "ממונא", "אבל", "לבושת", "דלא", "חסריה", "ממונא", "יהבינן:"]

def words : List String := paragraph21 ++ paragraph22
abbrev timeGiven (causedMonetaryLoss isShame : Bool) := isShame && !causedMonetaryLoss

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 3 = ["והאמר", "רבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 12).take 4 = ["אין", "נותנין", "זמן", "לחבלות"]) ∧
    (timeGiven true false = false ∧ timeGiven true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 24).take 5 = ["אבל", "לבושת", "דלא", "חסריה", "ממונא"]) ∧
    (timeGiven false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoTimeToPayForInjury
