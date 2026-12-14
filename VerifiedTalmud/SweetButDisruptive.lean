import VerifiedTalmud.Catalog
/-! 10b:17. The flags record a sweet sound and disruption of the melody. Both features are attributed to it. -/
namespace Talmud.SweetButDisruptive
open Catalog

def words : List String := ["וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "הרדולים", "לא", "היה", "במקדש", "מאי", "הרדולים", "אמר", "אביי", "טבלא", "גורגדנא", "מפני", "שקולו", "ערב", "ומערבב", "את", "הנעימה:"]

abbrev used (_sweet disrupts : Bool) := !disrupts

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["הרדולים", "לא", "היה", "במקדש"]) ∧
    (used s d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 6 = ["מפני", "שקולו", "ערב", "ומערבב", "את", "הנעימה:"]) ∧
    (used true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SweetButDisruptive
