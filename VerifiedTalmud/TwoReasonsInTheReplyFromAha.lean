import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22b:18. Model the objection as requiring both the premise of one-sided benefit and the absence of an independent textual equation of the cases. Compare challenging the premise and adducing the scriptural comparison. Keep the second argument separate. Taking the scriptural equation as decisive blocks the distinction regardless of how benefit is assessed. -/
namespace Talmud.TwoReasonsInTheReplyFromAha
open Catalog

def words : List String := ["שלא", "כדרכה", "מאי", "איכא", "למימר", "אמר", "רב", "אחיי", "[בר", "אדא]", "דמן", "אחא", "מאן", "לימא", "לן", "דלאו", "הנאה", "אית", "להו", "לתרוייהו", "ועוד", "משכבי", "אשה", "כתיב", "הקישה", "הכתוב", "כדרכה", "לשלא", "כדרכה"]


def excluded (oneSided equated : Bool) := oneSided && !equated

def inPassage (p : Person) : Bool :=
  if p = «rav-ahai-of-aha» then decide ((words.drop 6).take 6 = ["רב", "אחיי", "[בר", "אדא]", "דמן", "אחא"]) else
  false

theorem independentReplies (b e : Bool) :
    (inPassage «rav-ahai-of-aha» = true ∧
     (words.drop 12).take 8 = ["מאן", "לימא", "לן", "דלאו", "הנאה", "אית", "להו", "לתרוייהו"] ∧
     (words.drop 20).take 4 = ["ועוד", "משכבי", "אשה", "כתיב"]) ∧
    (excluded false e = false ∧ excluded b true = false ∧ excluded true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem whereThePremiseMatters (e : Bool) :
    (inPassage «rav-ahai-of-aha» = true ∧
     (words.drop 20).take 9 = ["ועוד", "משכבי", "אשה", "כתיב", "הקישה", "הכתוב", "כדרכה", "לשלא", "כדרכה"]) ∧
    (excluded false e ≠ excluded true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoReasonsInTheReplyFromAha
