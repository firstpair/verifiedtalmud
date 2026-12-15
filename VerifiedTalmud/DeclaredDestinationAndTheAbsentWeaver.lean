import VerifiedTalmud.Catalog
/-! 26a:1–3. Use distances along the route in the narrative. Assume Pumbedita is farther by a positive increment. Count the absent weaver once in a nonempty group and keep the reported interval separate from the headcount. -/
namespace Talmud.DeclaredDestinationAndTheAbsentWeaver
open Catalog

def paragraph1 : List String := ["לבי", "תורתא", "פגעו", "ביה", "גנבי", "אמרו", "ליה", "לאן", "קאזלת", "אמר", "להן", "לפומבדיתא", "כי", "מטא", "לבי", "תורתא", "פריש", "אמרו", "ליה", "תלמידא", "דיהודה", "רמאה", "את", "אמר", "להו", "ידעיתו", "ליה", "יהא", "רעוא", "דליהוו", "הנהו", "אינשי", "בשמתיה"]
def paragraph2 : List String := ["אזלו", "עבדו", "גניבתא", "עשרין", "ותרתין", "שנין", "ולא", "אצלחו", "כיון", "דחזו", "אתו", "כולהו", "תבעו", "שמתייהו", "והוה", "בהו", "חד", "גירדנא", "דלא", "אתא", "לשרויה", "שמתיה", "אכלי'", "אריא", "היינו", "דאמרי", "אינשי", "גירדנא", "דלא", "טייזן", "שתא", "בציר", "משני"]
def paragraph3 : List String := ["תא", "חזי", "מה", "בין", "גנבי", "בבל", "ולסטין", "דארץ", "ישראל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev failedYears := 20 + 2
abbrev requests (groupSize : Nat) := groupSize - 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 1 = ["דיהודה"]) else
  false

theorem textualCase (stop extra : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 8 = ["אמר", "להן", "לפומבדיתא", "כי", "מטא", "לבי", "תורתא", "פריש"] ∧
     (words.drop 19).take 4 = ["תלמידא", "דיהודה", "רמאה", "את"]) ∧
    (0 < extra → stop < stop + extra) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 36).take 5 = ["עשרין", "ותרתין", "שנין", "ולא", "אצלחו"] ∧
     (words.drop 47).take 6 = ["והוה", "בהו", "חד", "גירדנא", "דלא", "אתא"]) ∧
    (0 < n → requests n + 1 = n ∧ failedYears = 22) := by
  refine ⟨by decide, ?_⟩
  unfold requests failedYears; omega

end Talmud.DeclaredDestinationAndTheAbsentWeaver
