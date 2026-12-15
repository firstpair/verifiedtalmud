import VerifiedTalmud.Catalog
import VerifiedTalmud.OrdinaryWalkingWithAttachedLoads
/-! 17b:7. Fix ordinary walking in the injured party’s courtyard. The false branch represents direct damage including attached loads. Compare the scope explicitly covered by the ordinary walking clause with its extension to pebbles. Silence in the first clause leaves the amount unspecified. -/
namespace Talmud.WalkingLoadsAndSumkhosOnPebbles
open Catalog

def words : List String := ["תנו", "רבנן", "בהמה", "מועדת", "להלך", "כדרכה", "ולשבר", "כיצד", "בהמה", "שנכנסה", "לחצר", "הניזק", "והזיקה", "בגופה", "דרך", "הלוכה", "ובשערה", "דרך", "הלוכה", "באוכף", "שעליה", "ובשליף", "שעליה", "ובפרומביא", "שבפיה", "ובזוג", "שבצוארה", "וחמור", "במשאו", "משלם", "נזק", "שלם", "סומכוס", "אומר", "צרורות", "וחזיר", "שהיה", "נובר", "באשפה", "והזיק", "משלם", "נזק", "שלם"]

abbrev full (sumkhos pebbles : Bool) := !pebbles || sumkhos

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 32).take 1 = ["סומכוס"]) else
  false

abbrev parallelWords := (words.drop 7).take 22

theorem textualCase (s : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 19).take 4 = ["באוכף", "שעליה", "ובשליף", "שעליה"] ∧
     (words.drop 27).take 5 = ["וחמור", "במשאו", "משלם", "נזק", "שלם"] ∧
     parallelWords = ((Talmud.OrdinaryWalkingWithAttachedLoads.words).drop 8).take 22) ∧
    (full s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 32).take 11 = ["סומכוס", "אומר", "צרורות", "וחזיר", "שהיה", "נובר", "באשפה", "והזיק", "משלם", "נזק", "שלם"]) ∧
    (full true p ≠ full false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WalkingLoadsAndSumkhosOnPebbles
