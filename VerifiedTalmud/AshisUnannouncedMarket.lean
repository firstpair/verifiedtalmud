import VerifiedTalmud.Catalog
/-! 94b:9. All clauses share the unannounced market. With that setting fixed the particular risk is a witness to the transaction. A Jewish observer might infer the meat was kosher. The test tracks that motivation, without making actual observation a prerequisite of the decree. -/
namespace Talmud.AshisUnannouncedMarket
open Catalog

def words : List String := ["רב", "אשי", "אמר", "כולה", "במקום", "שאין", "מכריזין", "ומציעתא", "גזירה", "שמא", "ימכרנה", "בפני", "ישראל"]

abbrev concern (announced observer : Bool) := !announced && observer

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["כולה", "במקום", "שאין", "מכריזין"]) ∧
    (concern false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 6 = ["ומציעתא", "גזירה", "שמא", "ימכרנה", "בפני", "ישראל"]) ∧
    (concern false true = true ∧ concern false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshisUnannouncedMarket
