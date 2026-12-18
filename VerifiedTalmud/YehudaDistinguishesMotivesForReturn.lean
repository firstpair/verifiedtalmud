import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 86a:16. Encode the two alternatives of the first clause as an inclusive disjunction. Exchanging the two motives preserves the classification even when only one is present. Treat suffering separately. The clauses select exactly one group if and only if suffering is present precisely when both first motives are absent. No assumption that actual motives must be exclusive is required. -/
namespace Talmud.YehudaDistinguishesMotivesForReturn
open Catalog

def words : List String := ["רב", "יהודה", "רמי", "כתיב", "שובו", "בנים", "שובבים", "ארפא", "משובותיכם", "וכתיב", "(ירמיהו", "ג,", "יד)", "(הנה)", "אנכי", "בעלתי", "בכם", "ולקחתי", "אתכם", "אחד", "מעיר", "ושנים", "ממשפחה", "ל\"ק", "כאן", "מאהבה", "או", "מיראה", "כאן", "ע\"י", "יסורין", "אמר", "רבי", "לוי", "גדולה", "תשובה", "שמגעת", "עד", "כסא", "הכבוד", "שנא'", "(הושע", "יד,", "ב)", "שובה", "ישראל", "עד", "ה'", "אלהיך"]

def firstReading (love fear : Bool) := love || fear

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-levi» then decide ((words.drop 32).take 2 = ["רבי", "לוי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 10).take 1 = ["(ירמיהו"]) else
  if p = «hoshea-(the-prophet)» then decide ((words.drop 41).take 1 = ["(הושע"]) else
  false

theorem textualCase (l f : Bool) :
    (participant «jeremiah» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 4).take 3 = ["שובו", "בנים", "שובבים"] ∧
     (words.drop 24).take 4 = ["כאן", "מאהבה", "או", "מיראה"] ∧
     (words.drop 28).take 3 = ["כאן", "ע\"י", "יסורין"]) ∧
    (firstReading l f = firstReading f l ∧ firstReading true false = firstReading false true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence (l f s : Bool) :
    (participant «jeremiah» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 24).take 4 = ["כאן", "מאהבה", "או", "מיראה"] ∧
     (words.drop 28).take 3 = ["כאן", "ע\"י", "יסורין"] ∧
     (words.drop 34).take 2 = ["גדולה", "תשובה"]) ∧
    (firstReading l f ≠ s ↔ (s = true ↔ l = false ∧ f = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> cases s <;> decide

end Talmud.YehudaDistinguishesMotivesForReturn
