import VerifiedTalmud.Catalog
/-! 66a:3. Model the ancient baraita’s two asserted attributions, assuming it supplies a determinate yes or no observation. This establishes exclusivity within the passage and makes no claim of diagnostic accuracy. Keep the location fixed. The continuation associated with Rabbi Yehuda HaNasi allows testimony about a wound but distinguishes a finding of different appearance. Test only those textual conditions. -/
namespace Talmud.LocationAndAttributionInTheBaraita
open Catalog

def words : List String := ["כיצד", "בודקת", "את", "עצמה", "מביאה", "שפופרת", "ובתוכה", "מכחול", "ומוך", "מונח", "על", "ראשו", "אם", "נמצא", "דם", "על", "ראש", "המוך", "בידוע", "שמן", "המקור", "הוא", "בא", "לא", "נמצא", "דם", "על", "ראשו", "בידוע", "שמן", "הצדדין", "הוא", "בא"]
def context66ap5 : List String := ["ואם", "היה", "דם", "מכתה", "משונה", "מדם", "ראייתה", "אינה", "תולה", "ונאמנת", "אשה", "לומר", "מכה", "יש", "לי", "במקור", "שממנה", "דם", "יוצא", "דברי", "רבי"]
def context66ap4 : List String := ["ואם", "יש", "לה", "מכה", "באותו", "מקום", "תולה", "במכתה", "ואם", "יש", "לה", "וסת", "תולה", "בוסתה"]


def attribution (tip : Bool) := (tip,!tip)
def eligible (wound differs : Bool) := wound && !differs

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context66ap5.drop 19).take 2 = ["דברי", "רבי"]) else
  false

theorem branches (t : Bool) :
    ((words.drop 12).take 11 = ["אם", "נמצא", "דם", "על", "ראש", "המוך", "בידוע", "שמן", "המקור", "הוא", "בא"] ∧
     (words.drop 23).take 10 = ["לא", "נמצא", "דם", "על", "ראשו", "בידוע", "שמן", "הצדדין", "הוא", "בא"]) ∧
    ((attribution t).1 ≠ (attribution t).2 ∧ ((attribution t).1 || (attribution t).2) = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem independent (w d : Bool) :
    (inPassage «rabi» = true ∧
     (context66ap4.drop 0).take 8 = ["ואם", "יש", "לה", "מכה", "באותו", "מקום", "תולה", "במכתה"] ∧
     (context66ap5.drop 0).take 9 = ["ואם", "היה", "דם", "מכתה", "משונה", "מדם", "ראייתה", "אינה", "תולה"] ∧
     (words.drop 18).take 5 = ["בידוע", "שמן", "המקור", "הוא", "בא"]) ∧
    ((attribution true).1 = true ∧ (eligible w d ≠ w ↔ w = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.LocationAndAttributionInTheBaraita
