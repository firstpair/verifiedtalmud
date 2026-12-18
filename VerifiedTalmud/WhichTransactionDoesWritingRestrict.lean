import VerifiedTalmud.Catalog
/-! 5a:7–8. The context is divorce. Apply the exclusion locally to payment and test the proposed reverse reading against written betrothal. Treat writing as a necessary condition for severance in the alternative derivation from scroll. No sufficiency claim about any particular document follows. -/
namespace Talmud.WhichTransactionDoesWritingRestrict
open Catalog

def paragraph7 : List String := ["ומה", "ראית", "מסתברא", "קאי", "בגירושין", "ממעט", "גירושין", "קאי", "בגירושין", "וממעט", "קידושין"]
def paragraph8 : List String := ["ולרבי", "יוסי", "הגלילי", "דאפיק", "ליה", "להאי", "קרא", "לדרשא", "אחרינא", "שאינה", "מתגרשת", "בכסף", "מנא", "ליה", "אמר", "קרא", "(דברים", "כד,", "א)", "ספר", "כריתות", "ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]

def words : List String := paragraph7 ++ paragraph8
inductive Act1290 where
  | divorce | betrothal
  deriving DecidableEq
open Act1290
abbrev excluded1290 (context act : Act1290) (written : Bool) := act = context ∧ written = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 12).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 4 = ["קאי", "בגירושין", "ממעט", "גירושין"]) ∧
    (excluded1290 divorce divorce false ∧ ¬ excluded1290 divorce betrothal true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 32).take 6 = ["ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]) ∧
    (excluded1290 divorce divorce w ↔ ¬ (w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhichTransactionDoesWritingRestrict
