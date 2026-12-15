import VerifiedTalmud.Catalog
/-! 24b:1–2. The first flag marks witnesses who knew their testimony would complete the forewarning, the second that they came to make the ox forewarned. The first set say they could not know others would come after three days, so without that knowledge they are not liable. The flags are as before. Rav Ashi reports Rav Kahana (left unnamed by convention): the last witnesses say they came only to make the man pay half damage, not to forewarn the ox, so they are not liable either. -/
namespace Talmud.WitnessesWhoMadeTheOxForewarned
open Catalog

def paragraph1 : List String := ["אלא", "אי", "אמרת", "לייעודי", "גברא", "לימרו", "הנך", "קמאי", "אנן", "מי", "הוה", "ידעינן", "דבתר", "שלשה", "יומי", "אתו", "הני", "ומייעדי", "ליה"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתא", "קמיה", "דרב", "כהנא", "ואמר", "לי", "ולייעודי", "תורא", "מי", "ניחא", "ולימרו", "הנך", "בתראי", "אנן", "מנא", "ידעינן", "דכל", "דקאי", "בי", "דינא", "לאסהודי", "בתורא", "קאתו", "אנן", "לחיובי", "גברא", "פלגא", "נזקא", "אתינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableWitnesses (knewOutcome aimedAtOx : Bool) : Bool := knewOutcome && aimedAtOx

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 20).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 11 = ["אנן", "מי", "הוה", "ידעינן", "דבתר", "שלשה", "יומי", "אתו", "הני", "ומייעדי", "ליה"]) ∧
    (liableWitnesses false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 46).take 6 = ["אנן", "לחיובי", "גברא", "פלגא", "נזקא", "אתינן"]) ∧
    (liableWitnesses k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WitnessesWhoMadeTheOxForewarned
