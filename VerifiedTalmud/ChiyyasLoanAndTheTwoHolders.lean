import VerifiedTalmud.Catalog
/-! 4a:11. Fix the creditor’s partial evidence. In the counterfactual the debtor also has witnesses establishing that nothing remains due. Both holders have support from possession, yet both swear. The same pattern of bilateral support gives different results in the two examples. -/
namespace Talmud.ChiyyasLoanAndTheTwoHolders
open Catalog

def words : List String := ["אלא", "דקאמר", "ותנא", "תונא", "מי", "דמי", "התם", "למלוה", "אית", "ליה", "סהדי", "ללוה", "לית", "ליה", "סהדי", "דלא", "מסיק", "ליה", "ולא", "מידי", "דאי", "הוו", "ליה", "סהדי", "ללוה", "דלא", "מסיק", "ליה", "ולא", "מידי", "לא", "בעי", "רבי", "חייא", "לאשתבועי", "הכא", "כי", "היכי", "דאנן", "סהדי", "בהאי", "אנן", "סהדי", "בהאי", "ואפילו", "הכי", "משתבעי"]

abbrev oath (garment bothSupported : Bool) := garment || !bothSupported

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 32).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 8 = ["למלוה", "אית", "ליה", "סהדי", "ללוה", "לית", "ליה", "סהדי"] ∧
     (words.drop 30).take 5 = ["לא", "בעי", "רבי", "חייא", "לאשתבועי"]) ∧
    (oath false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 35).take 12 = ["הכא", "כי", "היכי", "דאנן", "סהדי", "בהאי", "אנן", "סהדי", "בהאי", "ואפילו", "הכי", "משתבעי"]) ∧
    (oath true true = true ∧ oath true true ≠ oath false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChiyyasLoanAndTheTwoHolders
