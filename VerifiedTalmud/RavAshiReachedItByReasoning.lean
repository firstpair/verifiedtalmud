import VerifiedTalmud.Catalog
/-! 7a:1. Rav Ashi did not hear Rabba bar bar Ḥana’s statement about speaking calmly; flags: he heard it, he reasoned it out. He fulfilled it through his own reasoning, which suffices even without having heard it. -/
namespace Talmud.RavAshiReachedItByReasoning
open Catalog

def words : List String := ["למימרינהו", "בניחותא", "כי", "היכי", "דליקבלו", "מיניה", "אמר", "ר'", "אשי", "אנא", "לא", "שמיעא", "לי", "הא", "דרבה", "בר", "בר", "חנה", "וקיימתיה", "מסברא"]

abbrev fulfilled (heard reasoned : Bool) : Bool := heard || reasoned

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 1 = ["אשי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 14).take 4 = ["דרבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 9).take 9 = ["אנא", "לא", "שמיעא", "לי", "הא", "דרבה", "בר", "בר", "חנה"]) ∧
    (fulfilled false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 18).take 2 = ["וקיימתיה", "מסברא"]) ∧
    (fulfilled false true = true ∧ fulfilled false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAshiReachedItByReasoning
