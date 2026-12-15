import VerifiedTalmud.Catalog
/-! 7b:16–19. Label the night by the date it begins. This schedules the normal search without deciding late searches. Restrict the choice to the listed sources. All three alternative flags false denotes a lamp. -/
namespace Talmud.TheLampAndTheSearchOnTheFourteenth
open Catalog

def paragraph16 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "לילי", "י\"ד", "בודקים", "את", "החמץ", "לאור", "הנר", "אף", "על", "פי", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "שבעת", "ימים", "שאור", "לא", "ימצא", "ואומר", "ויחפש", "בגדול", "החל", "ובקטן", "כלה", "ואומר", "בעת", "ההיא", "אחפש", "את", "ירושלים", "בנרות", "ואומר", "נר", "(אלהים)", "[ה']", "נשמת", "אדם", "חופש"]
def paragraph17 : List String := ["מאי", "ואומר"]
def paragraph18 : List String := ["וכי", "תימא", "האי", "בעת", "ההיא", "קולא", "הוא", "דקאמר", "רחמנא", "לא", "בדיקנא", "לה", "בירושלים", "בנהורא", "דאבוקה", "דנפיש", "נהורא", "טובא", "אלא", "בנהורא", "דשרגא", "דזוטר", "נהורא", "טפי", "דעון", "רבה", "משתכח", "ועון", "זוטר", "לא", "משתכח", "תא", "שמע", "נר", "ה'", "נשמת", "אדם:"]
def paragraph19 : List String := ["תנו", "רבנן", "אין", "בודקין", "לא", "לאור", "החמה", "ולא", "לאור", "הלבנה", "ולא", "לאור", "האבוקה", "אלא", "לאור", "הנר"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev scheduled (day : Nat) (night : Bool) := day = 14 ∧ night = true
abbrev byLamp (sun moon torch : Bool) := !(sun || moon || torch)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 11 = ["תנא", "דבי", "ר'", "ישמעאל", "לילי", "י\"ד", "בודקים", "את", "החמץ", "לאור", "הנר"]) ∧
    (scheduled 14 true ∧ ¬ scheduled 14 false ∧ ¬ scheduled 13 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s m t : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 86).take 14 = ["אין", "בודקין", "לא", "לאור", "החמה", "ולא", "לאור", "הלבנה", "ולא", "לאור", "האבוקה", "אלא", "לאור", "הנר"]) ∧
    (byLamp s m t = true ↔ s = false ∧ m = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases t <;> decide

end Talmud.TheLampAndTheSearchOnTheFourteenth
