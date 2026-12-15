import VerifiedTalmud.Catalog
/-! 103b:18. The flags mark that the first clause is Rabbi Elazar son of Rabbi Shimon’s and that one mishna follows one tanna. Rava infers the latter clause is his too only from both. The abbreviation ר״א is settled as Elazar by “son of Rabbi Shimon”. The flags mark that the offering was flayed and that the flesh became disqualified only after the flaying. Read with Rabbi Elazar son of Rabbi Shimon, the priests acquire the hide only then. -/
namespace Talmud.RavaKeepsTheHidesWithElazar
open Catalog

def words : List String := ["רבא", "אמר", "מדרישא", "ר\"א", "ברבי", "שמעון", "סיפא", "נמי", "ר\"א", "בר\"ש", "מאי", "קודם", "הפשט"]

abbrev latterByElazar (formerIsElazar oneTanna : Bool) : Bool := formerIsElazar && oneTanna
abbrev priestsGetHide (flayedFirst disqualifiedAfter : Bool) : Bool := flayedFirst && disqualifiedAfter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 3).take 3 = ["ר\"א", "ברבי", "שמעון"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 2).take 6 = ["מדרישא", "ר\"א", "ברבי", "שמעון", "סיפא", "נמי"]) ∧
    (latterByElazar f o = true ↔ f = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (f d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 10).take 3 = ["מאי", "קודם", "הפשט"]) ∧
    (priestsGetHide f d = true ↔ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.RavaKeepsTheHidesWithElazar
