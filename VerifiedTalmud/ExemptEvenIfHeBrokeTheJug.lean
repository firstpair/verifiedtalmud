import VerifiedTalmud.Catalog
/-! 28a:15–16. The first flag marks that he stumbled on it, the second Rav Zevid’s reading in Rava’s name that the same holds when he broke it deliberately. The inference from the mishna that deliberate breaking is liable holds only without that reading. The first flag marks a jug left in the public domain, the second that the passer-by stumbled. By Rav Zevid in Rava’s name the mishna speaks of stumbling for this clause: one who breaks it deliberately and is hurt has harmed himself. -/
namespace Talmud.ExemptEvenIfHeBrokeTheJug
open Catalog

def paragraph15 : List String := ["ת\"ש", "המניח", "את", "הכד", "ברה\"ר", "ובא", "אחר", "ונתקל", "בה", "ושברה", "פטור", "טעמא", "דנתקל", "בה", "הא", "שברה", "חייב"]
def paragraph16 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "הוא", "הדין", "אפי'", "שברה", "והאי", "דקתני", "נתקל", "איידי", "דקבעי", "למיתני", "סיפא", "אם", "הוזק", "בעל", "חבית", "חייב", "בנזקו", "דדוקא", "נתקל", "אבל", "שבר", "לא", "דהוא", "אזיק", "נפשיה", "קתני", "רישא", "נתקל"]

def words : List String := paragraph15 ++ paragraph16
abbrev exemptForJug (stumbled zevidReading : Bool) := stumbled || zevidReading
abbrev ownerPaysInjury (jugInPublic stumbled : Bool) := jugInPublic && stumbled

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 17).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["ונתקל", "בה", "ושברה", "פטור"]) ∧
    (exemptForJug true z = true ∧ exemptForJug false false = false ∧ exemptForJug false true = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 6 = ["אם", "הוזק", "בעל", "חבית", "חייב", "בנזקו"]) ∧
    (ownerPaysInjury true true = true ∧ ownerPaysInjury true false = false ∧ ownerPaysInjury false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExemptEvenIfHeBrokeTheJug
