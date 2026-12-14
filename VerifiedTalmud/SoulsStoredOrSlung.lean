import VerifiedTalmud.Catalog
/-! 152b:7. A true flag marks the righteous and a false flag the wicked. Only the two groups named are modeled. Rabbi Eliezer is linked to Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.SoulsStoredOrSlung
open Catalog

def words : List String := ["תניא", "ר'", "אליעזר", "אומר", "נשמתן", "של", "צדיקים", "גנוזות", "תחת", "כסא", "הכבוד", "שנאמר", "והיתה", "נפש", "אדני", "צרורה", "בצרור", "החיים", "ושל", "רשעים", "זוממות", "והולכות", "[ומלאך", "אחד", "עומד", "בסוף", "העולם", "ומלאך", "אחר", "עומד", "בסוף", "העולם", "ומקלעין", "נשמתן", "זה", "לזה]", "שנא'", "ואת", "נפש", "אויביך", "יקלענה", "בתוך", "כף", "הקלע"]

abbrev stored (righteous : Bool) := righteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 7 = ["נשמתן", "של", "צדיקים", "גנוזות", "תחת", "כסא", "הכבוד"]) ∧
    (stored r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 4 = ["ושל", "רשעים", "זוממות", "והולכות"]) ∧
    (stored a ≠ stored b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SoulsStoredOrSlung
