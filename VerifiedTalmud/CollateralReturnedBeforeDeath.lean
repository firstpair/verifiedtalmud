import VerifiedTalmud.Catalog
/-! 104a:13. The first flag marks that the creditor wrote the clause, the second that the debtor received his pledge back before dying. With the clause written, the creditor acquires it. The creditor may take it from the sons even without the clause, so a returned pledge alone suffices. -/
namespace Talmud.CollateralReturnedBeforeDeath
open Catalog

def words : List String := ["טעמא", "דכתב", "ליה", "הכי", "הא", "אי", "לא", "כתב", "ליה", "הכי", "לא", "קניא", "והא", "אמר", "רבי", "יוחנן", "משכנו", "והשיב", "לו", "המשכון", "ומת", "שומטו", "מעל", "גבי", "בניו"]

abbrev acquires (wroteClause returnedPledge : Bool) : Bool := wroteClause || returnedPledge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["טעמא", "דכתב", "ליה", "הכי"]) ∧
    (acquires true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 9 = ["משכנו", "והשיב", "לו", "המשכון", "ומת", "שומטו", "מעל", "גבי", "בניו"]) ∧
    (acquires w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CollateralReturnedBeforeDeath
