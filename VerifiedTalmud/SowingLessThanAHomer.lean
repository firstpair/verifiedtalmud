import VerifiedTalmud.Catalog
/-! 61a:3. In quarter-kav units take a homer to be thirty se’a of six kav each. Including even one quarter gives a counterexample to the proposed minimum throughout the positive sub-homer range of sowable land. In Mar Ukva bar Ḥama’s case changing the ability to sow matters even for sizes below the unit of valuation. Neglect physical features other than sowability. -/
namespace Talmud.SowingLessThanAHomer
open Catalog

def words : List String := ["שדה", "מה", "ת\"ל", "לפי", "שנאמר", "(ויקרא", "כז,", "טז)", "זרע", "חומר", "שעורים", "בחמשים", "אין", "לי", "אלא", "שהקדיש", "בענין", "הזה", "מנין", "לרבות", "לתך", "וחצי", "לתך", "סאה", "תרקב", "וחצי", "תרקב", "ואפי'", "רובע", "מנין", "ת\"ל", "שדה", "מכל", "מקום"]
def context61ap4 : List String := ["אמר", "מר", "עוקבא", "בר", "חמא", "הכא", "בנקעים", "מלאים", "מים", "עסקינן", "משום", "דלאו", "בני", "זריעה", "נינהו", "דיקא", "נמי", "דקתני", "דומיא", "דסלעים", "גבוהים", "ש\"מ"]
def context61ap2 : List String := ["והוינן", "בה", "נהי", "דבהדי", "ארעא", "לא", "קדשו", "נקדשו", "באפי", "נפשייהו", "וכי", "תימא", "כמה", "דלא", "הוי", "בית", "כור", "לא", "חשיב", "ורמינהו"]


def counts (units : Nat) (sowable : Bool) := 0 < units ∧ sowable = true
def fullOnly (units : Nat) := 720 ≤ units

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((context61ap4.drop 1).take 4 = ["מר", "עוקבא", "בר", "חמא"]) else
  false

theorem smallestListed (x : Nat) :
    ((context61ap2.drop 7).take 3 = ["נקדשו", "באפי", "נפשייהו"] ∧
     (words.drop 8).take 4 = ["זרע", "חומר", "שעורים", "בחמשים"] ∧
     (words.drop 27).take 7 = ["ואפי'", "רובע", "מנין", "ת\"ל", "שדה", "מכל", "מקום"]) ∧
    ((0 < x ∧ x < 720) ↔ counts x true ∧ ¬ fullOnly x) := by
  refine ⟨by decide, ?_⟩
  simp [counts, fullOnly] <;> omega

theorem water (x : Nat) :
    (inPassage «mar-ukva-b-chama» = true ∧
     (context61ap4.drop 10).take 5 = ["משום", "דלאו", "בני", "זריעה", "נינהו"] ∧
     (words.drop 18).take 9 = ["מנין", "לרבות", "לתך", "וחצי", "לתך", "סאה", "תרקב", "וחצי", "תרקב"]) ∧
    ((counts x true ∧ ¬ counts x false) ↔ 0 < x) := by
  refine ⟨by decide, ?_⟩
  simp [counts]

end Talmud.SowingLessThanAHomer
