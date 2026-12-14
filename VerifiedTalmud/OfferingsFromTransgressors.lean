import VerifiedTalmud.Catalog
/-! 69b:4–6. The first flag marks an Israelite and the second an apostate to the whole Torah. The first flag marks one who libates wine to idols and the second one who desecrates Shabbat in public. Rav Ashi infers that this tanna treats Shabbat like idolatry. -/
namespace Talmud.OfferingsFromTransgressors
open Catalog

def paragraph4 : List String := ["רב", "אשי", "אמר", "האי", "תנא", "הוא", "דחמירא", "עליה", "שבת", "כע\"ז"]
def paragraph5 : List String := ["כדתניא", "(ויקרא", "א,", "ב)", "מכם", "ולא", "כולכם", "פרט", "למומר", "מכם", "בכם", "חלקתי", "ולא", "באומות"]
def paragraph6 : List String := ["מן", "הבהמה", "להביא", "בני", "אדם", "הדומין", "לבהמה", "מכאן", "אמרו", "מקבלין", "קרבנות", "מפושעי", "ישראל", "כדי", "שיחזרו", "בתשובה", "חוץ", "מן", "המומר", "והמנסך", "יין", "והמחלל", "שבתות", "בפרהסיא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev offeringAccepted (israelite apostate : Bool) := israelite && !apostate
abbrev excluded (idolatry publicShabbat : Bool) := idolatry || publicShabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (i a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 14).take 5 = ["מכם", "ולא", "כולכם", "פרט", "למומר"]) ∧
    (offeringAccepted i a = true ↔ i = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

theorem consequence (i s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 40).take 8 = ["חוץ", "מן", "המומר", "והמנסך", "יין", "והמחלל", "שבתות", "בפרהסיא"]) ∧
    (excluded i s = false ↔ i = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

end Talmud.OfferingsFromTransgressors
