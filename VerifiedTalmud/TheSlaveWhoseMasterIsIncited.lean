import VerifiedTalmud.Catalog
/-! 5a:4–5. The first flag says others incite the master against the slave, the second that the master is persuaded. Rabbi Yoḥanan asks what hope a slave has whose master is incited and persuaded; without both, the slave is not lost. The first flag says a fig is ripe, the second that it is wanted for the road. The picker left the ripe figs and took unripe ones for his journey, since those keep; Rabbi Yoḥanan applied “He puts no trust in His holy ones” to the righteous taken early. -/
namespace Talmud.TheSlaveWhoseMasterIsIncited
open Catalog

def paragraph4 : List String := ["רבי", "יוחנן", "כי", "מטי", "להאי", "קרא", "בכי", "(איוב", "ב,", "ג)", "ותסיתני", "בו", "לבלעו", "חנם", "עבד", "שרבו", "מסיתין", "לו", "וניסת", "תקנה", "יש", "לו", "רבי", "יוחנן", "כי", "מטי", "להאי", "קרא", "בכי", "(איוב", "טו,", "טו)", "הן", "בקדושיו", "לא", "יאמין", "אי", "בקדושיו", "לא", "יאמין", "במאן", "יאמין"]
def paragraph5 : List String := ["יומא", "חד", "הוה", "קא", "אזיל", "באורחא", "חזייה", "לההוא", "גברא", "דהוה", "מנקיט", "תאני", "שביק", "הנך", "דמטו", "ושקיל", "הנך", "דלא", "מטו", "א\"ל", "לאו", "הני", "מעלן", "טפי", "א\"ל", "הני", "לאורחא", "בעינן", "להו", "הני", "נטרן", "והני", "לא", "נטרן", "אמר", "היינו", "דכתיב", "הן", "בקדושיו", "לא", "יאמין"]

def words : List String := paragraph4 ++ paragraph5
abbrev hope (masterIncited masterYields : Bool) : Bool := !(masterIncited && masterYields)
abbrev picks (ripe forJourney : Bool) : Bool := !ripe && forJourney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["רבי", "יוחנן", "כי", "מטי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 8 = ["עבד", "שרבו", "מסיתין", "לו", "וניסת", "תקנה", "יש", "לו"]) ∧
    (hope true true = false ∧ hope false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 67).take 9 = ["הני", "לאורחא", "בעינן", "להו", "הני", "נטרן", "והני", "לא", "נטרן"]) ∧
    (picks false true = true ∧ picks true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSlaveWhoseMasterIsIncited
