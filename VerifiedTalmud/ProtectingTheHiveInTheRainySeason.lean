import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:17–18. The first flag marks honey now in the hive, so that the hive is not set aside; in the rainy season there is none. The second flag marks combs he designated for use; with it the cover is permitted even without honey, and the Gemara then asks why the baraita does not state the contrary case. -/
namespace Talmud.ProtectingTheHiveInTheRainySeason
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "רב", "עוקבא", "ממישן", "לרב", "אשי", "התינח", "בימות", "החמה", "דאיכא", "דבש", "בימות", "הגשמים", "מאי", "איכא", "למימר", "לא", "נצרכא", "אלא", "לאותן", "שתי", "חלות", "אותן", "שתי", "חלות", "מוקצות", "הן", "הכא", "במאי", "עסקינן", "שחשב", "עליהם"]
def paragraph18 : List String := ["אבל", "לא", "חשב", "עליהם", "מאי", "אסור", "אדתני", "ובלבד", "שלא", "יתכוין", "לצוד", "לפלוג", "ולתני", "בדידה", "במה", "דברים", "אמורים", "שחשב", "עליהן", "אבל", "לא", "חשב", "עליהם", "אסור"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayCoverHive (honeyNow combsDesignated : Bool) := honeyNow || combsDesignated

def inPassage (p : Person) : Bool :=
  if p = «rav-ukva-of-meishan» then decide ((words.drop 3).take 2 = ["עוקבא", "ממישן"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ukva-of-meishan» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["התינח", "בימות", "החמה", "דאיכא", "דבש"]) ∧
    (mayCoverHive true false = true ∧ mayCoverHive false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ukva-of-meishan» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 6 = ["אבל", "לא", "חשב", "עליהם", "מאי", "אסור"]) ∧
    (mayCoverHive false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProtectingTheHiveInTheRainySeason
