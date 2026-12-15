import VerifiedTalmud.Catalog
/-! 50a:6. The first flag says the intestines are perforated, the second that mucus seals the perforation. If sealed, the animal is kosher. רשב״ג of the baraita is taken to be Rabban Shimon ben Gamliel II. Rav Kahana, left unnamed by convention, explains it as the intestinal secretion that comes out under pressure. Intestines without a perforation are kosher in any case. -/
namespace Talmud.PerforatedIntestinesSealedByMucus
open Catalog

def words : List String := ["תניא", "רשב\"ג", "אומר", "בני", "מעיין", "שניקבו", "וליחה", "סותמתן", "כשרה", "מאי", "ליחה", "אמר", "רב", "כהנא", "שירקא", "דמעייא", "דנפיק", "אגב", "דוחקא"]

abbrev kosher (perforated sealedByMucus : Bool) : Bool := !perforated || sealedByMucus

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 6 = ["בני", "מעיין", "שניקבו", "וליחה", "סותמתן", "כשרה"]) ∧
    (kosher true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 5 = ["שירקא", "דמעייא", "דנפיק", "אגב", "דוחקא"]) ∧
    (kosher false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PerforatedIntestinesSealedByMucus
