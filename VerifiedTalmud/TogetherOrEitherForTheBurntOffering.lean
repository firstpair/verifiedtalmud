import VerifiedTalmud.Catalog
/-! 90b:14–15. The first flag marks that one detail is met, the second that both are, the third that the verse says “together”. One detail suffices unless the verse says “together”. Rabbi Yonatan here is the Tanna. The flags are as before. By his principle, “of the herd or of the flock” already lets one kind suffice, so the Gemara asks why a separate verse is needed; it goes on to answer that the verse was still needed. -/
namespace Talmud.TogetherOrEitherForTheBurntOffering
open Catalog

def paragraph14 : List String := ["ורבי", "יונתן", "למה", "לי", "קרא", "האמר", "עד", "שיפרוט", "לך", "הכתוב", "יחדו"]
def paragraph15 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא"]

def words : List String := paragraph14 ++ paragraph15
abbrev fulfilledByOne (one both saysTogether : Bool) : Bool := both || (one && !saysTogether)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 0).take 2 = ["ורבי", "יונתן"]) else
  false

theorem textualCase (o t : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 6).take 5 = ["עד", "שיפרוט", "לך", "הכתוב", "יחדו"]) ∧
    (fulfilledByOne true false t = !t ∧ fulfilledByOne o true t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (o b : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 5 = ["ורבי", "יונתן", "למה", "לי", "קרא"]) ∧
    (fulfilledByOne true false false = true ∧ fulfilledByOne o b true = b) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.TogetherOrEitherForTheBurntOffering
