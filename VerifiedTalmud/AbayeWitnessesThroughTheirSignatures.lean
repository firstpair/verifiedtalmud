import VerifiedTalmud.Catalog
/-! 20a:3. First, two marriage contracts are not a concern; and a receipt in any case collects from its date. The first flag is that there were two contracts; the second that the receipt bears its date. Abaye holds that the witnesses acquire for him through their signatures. The first flag is that the witnesses signed; the second that Abaye’s view is followed. -/
namespace Talmud.AbayeWitnessesThroughTheirSignatures
open Catalog

def words : List String := ["ואביי", "אמר", "חדא", "לשתי", "כתובות", "לא", "חיישינן", "ועוד", "שובר", "בזמנו", "טריף", "אביי", "לטעמיה", "דאמר", "עדיו", "בחתומיו", "זכין", "לו:"]

abbrev concern (twoContracts : Bool) (receiptDated : Bool) : Bool := twoContracts && !receiptDated
abbrev acquiresThroughSignatures (witnessesSigned abaye : Bool) : Bool := witnessesSigned && abaye

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 9 = ["חדא", "לשתי", "כתובות", "לא", "חיישינן", "ועוד", "שובר", "בזמנו", "טריף"]) ∧
    (concern t true = false ∧ concern false r = false ∧ concern true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["אביי", "לטעמיה", "דאמר", "עדיו", "בחתומיו", "זכין"]) ∧
    (acquiresThroughSignatures true true = true ∧ acquiresThroughSignatures s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AbayeWitnessesThroughTheirSignatures
