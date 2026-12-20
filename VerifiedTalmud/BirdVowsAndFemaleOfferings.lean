import VerifiedTalmud.Catalog
/-! 20a:11, 20a:19. Apply the reading of Rabbi Shimon by way of Rabbi Elazar ben Azarya. With the obligatory route excluded, a voluntary offering and the permissive reading of an unspecified vow are jointly necessary in this reply. In the alternative report to Rabbi Yoḥanan, compare the absence of a female guilt category with a female burnt category available through birds. This tests the scope of Rabbi Shimon’s precedent. -/
namespace Talmud.BirdVowsAndFemaleOfferings
open Catalog

def paragraph11 : List String := ["אי", "הכי", "הכא", "נמי", "הא", "לאו", "עולת", "העוף", "קמייתי"]
def paragraph19 : List String := ["אימור", "דא\"ר", "שמעון", "גבי", "נקבה", "לאשם"]
def context20ap12 : List String := ["ר\"ש", "סבר", "לה", "כר'", "אלעזר", "בן", "עזריה", "דתנן", "הרי", "עלי", "עולה", "יביא", "כבש", "ר\"א", "בן", "עזריה", "אומר", "או", "תור", "או", "בני", "יונה"]
def context20ap17 : List String := ["ל\"א", "א\"ל", "ר'", "חייא", "בר", "אבא", "לרבי", "יוחנן", "מדקאמר", "ר'", "יהושע", "זכרים", "עצמן", "יקרבו", "עולות", "למימרא", "דקדושת", "הגוף", "אקדשינהו", "אי", "הכי", "נקבות", "אמאי", "ימכרו", "לצרכי", "שלמים", "בעיא", "רעייה"]
def context20bp1 : List String := ["דליכא", "שם", "אשם", "על", "אמו", "אבל", "גבי", "נקבה", "לעולה", "דאיכא", "שם", "עולה", "על", "אמו", "אפילו", "רבי", "שמעון", "מודה"]
def words : List String := paragraph11 ++ paragraph19

def available (obliged voluntary birdVow : Bool) :=
  obliged || (voluntary && birdVow)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context20ap12.drop 0).take 1 = ["ר\"ש"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context20ap12.drop 3).take 4 = ["כר'", "אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context20ap17.drop 3).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context20ap17.drop 6).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem alsoAVow (v b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 4).take 5 = ["הא", "לאו", "עולת", "העוף", "קמייתי"]) ∧
    (available false v b = true ↔ v = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem theLimitOfTheAnalogy (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context20bp1.drop 9).take 5 = ["דאיכא", "שם", "עולה", "על", "אמו"] ∧
     (context20bp1.drop 0).take 5 = ["דליכא", "שם", "אשם", "על", "אמו"] ∧
     (words.drop 12).take 3 = ["גבי", "נקבה", "לאשם"]) ∧
    (available false true b ≠ available false false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BirdVowsAndFemaleOfferings
