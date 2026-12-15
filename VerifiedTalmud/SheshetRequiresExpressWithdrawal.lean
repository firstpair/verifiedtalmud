import VerifiedTalmud.Catalog
/-! 21b:9–11. Consider the declaration and consent requirements only. Preserve a prior notice until express withdrawal. Interpret the demand for speech as cancellation of the earlier notice. Delivery and other formalities are held fixed. -/
namespace Talmud.SheshetRequiresExpressWithdrawal
open Catalog

def paragraph9 : List String := ["וכן", "בגיטי", "נשים", "כופין", "וכו':", "אמר", "רב", "ששת", "האי", "מאן", "דמסר", "מודעא", "אגיטא", "מודעיה", "מודעא", "פשיטא"]
def paragraph10 : List String := ["לא", "צריכא", "דעשאוה", "ואירצי", "מהו", "דתימא", "בטולי", "בטליה", "קמ\"ל"]
def paragraph11 : List String := ["דא\"כ", "ליתני", "עד", "שיתן", "מאי", "עד", "שיאמר", "עד", "דמבטל", "ליה", "למודעיה:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev outstanding (notice retract : Bool) := notice && !retract
abbrev obstacle (notice consent retract : Bool) := !consent || outstanding notice retract

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 10 = ["אמר", "רב", "ששת", "האי", "מאן", "דמסר", "מודעא", "אגיטא", "מודעיה", "מודעא"] ∧
     (words.drop 18).take 2 = ["דעשאוה", "ואירצי"]) ∧
    (obstacle n true false = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (c r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 10 = ["ליתני", "עד", "שיתן", "מאי", "עד", "שיאמר", "עד", "דמבטל", "ליה", "למודעיה:"]) ∧
    (obstacle true c r = false ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.SheshetRequiresExpressWithdrawal
