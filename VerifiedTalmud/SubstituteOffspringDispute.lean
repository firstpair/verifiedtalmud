import VerifiedTalmud.Catalog
/-! 18b:15–16. A true first flag adopts his answer that the clause is itself subject to the dispute and follows Rabbi Eliezer. A true second flag means the mother is itself offered, as with a substitute. Rava limits the dispute to the case where it is not. -/
namespace Talmud.SubstituteOffspringDispute
open Catalog

def paragraph15 : List String := ["גמ׳", "מאי", "שנא", "רישא", "דלא", "פליגי", "ומ\"ש", "סיפא", "דפליגי"]
def paragraph16 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "במחלוקת", "שנויה", "ור'", "אליעזר", "היא", "ורבא", "אמר", "אפילו", "תימא", "רבנן", "ע\"כ", "לא", "פליגי", "עליה", "דר'", "אליעזר", "אלא", "גבי", "מפריש", "נקבה", "לעולה", "דאימיה", "לא", "קריבה", "אבל", "תמורה", "דאימיה", "נמי", "קריבה", "אפילו", "רבנן", "מודו"]

def words : List String := paragraph15 ++ paragraph16
abbrev disputed (allDisputed motherOffered : Bool) := if allDisputed then true else !motherOffered

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 10).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["אליעזר"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["ורבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 5 = ["מאי", "שנא", "רישא", "דלא", "פליגי"] ∧
     (words.drop 14).take 2 = ["במחלוקת", "שנויה"]) ∧
    (disputed true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 8 = ["אבל", "תמורה", "דאימיה", "נמי", "קריבה", "אפילו", "רבנן", "מודו"]) ∧
    (disputed false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SubstituteOffspringDispute
