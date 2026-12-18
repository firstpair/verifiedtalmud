import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15a:9. Rav Hamnuna’s name is unqualified. Use additive units as an explicit model of the metaphor. A full measure is a necessary condition in the objection. The objection distinguishes triggering the threshold from being solely responsible. For a capacity of at least two, test a final unit added to an almost full measure. -/
namespace Talmud.HamnunaAndTheFullMeasure
open Catalog

def words : List String := ["וכן", "מצינו", "שלא", "נתחתם", "גזר", "דין", "וכו':", "ממאי", "דלמא", "דאכתי", "לא", "מלא", "סאתן", "דאמר", "רב", "המנונא", "אין", "הקב\"ה", "נפרע", "מן", "האדם", "עד", "שתתמלא", "סאתו", "שנאמר", "{איוב", "כ׳:כ״ב", "}", "במלאת", "ספקו", "יצר", "לו"]

abbrev full1259 (before last capacity : Nat) := capacity ≤ before + last

def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 14).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (before last cap : Nat) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 8).take 5 = ["דלמא", "דאכתי", "לא", "מלא", "סאתן"] ∧
     (words.drop 21).take 3 = ["עד", "שתתמלא", "סאתו"]) ∧
    ((before < cap ∧ full1259 before last cap) ↔ before < cap ∧ cap - before ≤ last) := by
  refine ⟨by decide, ?_⟩
  unfold full1259
  omega

theorem consequence (cap : Nat) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 7).take 6 = ["ממאי", "דלמא", "דאכתי", "לא", "מלא", "סאתן"]) ∧
    (2 ≤ cap → ¬ full1259 0 1 cap ∧ full1259 (cap-1) 1 cap) := by
  refine ⟨by decide, ?_⟩
  unfold full1259
  omega

end Talmud.HamnunaAndTheFullMeasure
