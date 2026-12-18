import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:2. Track the proposed sequence, with portion denoting transfer to the priest’s attendant. Compare proposed precedence only. The same two events appear in reverse order. -/
namespace Talmud.TheDisputeOverSequenceInTheOffering
open Catalog

def words : List String := ["בזיון", "קדשים", "דכתיב", "(שמואל", "א", "ב,", "טו)", "גם", "בטרם", "יקטירון", "את", "החלב", "ובא", "נער", "הכהן", "ואמר", "לאיש", "הזובח", "תנה", "בשר", "לצלות", "לכהן", "ולא", "יקח", "ממך", "בשר", "מבושל", "כי", "אם", "חי", "ויאמר", "אליו", "האיש", "קטר", "יקטירון", "כיום", "החלב", "וקח", "לך", "כאשר", "תאוה", "נפשך", "ואמר", "לו", "כי", "עתה", "תתן", "ואם", "לא", "לקחתי", "בחזקה", "ותהי", "חטאת", "הנערים", "גדולה", "מאד", "את", "פני", "ה'", "כי", "נאצו", "האנשים", "את", "מנחת", "ה'"]

inductive Event where | fat | portion deriving DecidableEq
abbrev order (immediate : Bool) := if immediate then [Event.portion,.fat] else [Event.fat,.portion]


def participant (p : Person) : Bool :=
  if p = «eli» then decide ((words.drop 13).take 2 = ["נער", "הכהן"]) else
  false

theorem textualCase  :
    (participant «eli» = true) ∧
    (((words.drop 33).take 9 = ["קטר", "יקטירון", "כיום", "החלב", "וקח", "לך", "כאשר", "תאוה", "נפשך"]) ∧
    ((order false).head? = some .fat)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (participant «eli» = true) ∧
    (((words.drop 44).take 3 = ["כי", "עתה", "תתן"] ∧
     (words.drop 59).take 6 = ["כי", "נאצו", "האנשים", "את", "מנחת", "ה'"]) ∧
    (order (!i) = (order i).reverse ∧ order true ≠ order false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheDisputeOverSequenceInTheOffering
