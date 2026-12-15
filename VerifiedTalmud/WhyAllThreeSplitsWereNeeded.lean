import VerifiedTalmud.Catalog
/-! 39b:3–4. The first flag marks that he performs no act, the second an act that looks like fixing tevel. In the eiruv case Rabbi Yehuda might be lenient only because nothing is done; for the basket one might think he concedes. Rabbi Yehuda is the Tanna rabbi-yehudah-b-ilai. The first flag marks a concern for a decree, the second the egg. For an egg there is a decree concern because of fallen fruit and seeping liquids, so one might think he concedes there. -/
namespace Talmud.WhyAllThreeSplitsWereNeeded
open Catalog

def paragraph3 : List String := ["וצריכא", "דאי", "אשמעינן", "ר\"ה", "בהא", "קאמר", "ר'", "יהודה", "משום", "דלא", "קעביד", "מידי", "אבל", "כלכלה", "דמיחזי", "כמתקן", "טיבלא", "אימא", "מודה", "להו", "לרבנן"]
def paragraph4 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דליכא", "למיגזר", "עלייהו", "אבל", "ביצה", "דאיכא", "למיגזר", "בה", "משום", "פירות", "הנושרין", "ומשום", "משקין", "שזבו", "אימא", "מודה", "להו", "לרבנן", "צריכא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev lenientCase (doesNothing looksLikeFixing : Bool) : Bool := doesNothing && !looksLikeFixing
abbrev mightConcede (decreeConcern egg : Bool) : Bool := decreeConcern && egg

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["משום", "דלא", "קעביד", "מידי"]) ∧
    (lenientCase true false = true ∧ lenientCase d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["משום", "פירות", "הנושרין", "ומשום", "משקין", "שזבו"]) ∧
    (mightConcede c true = c ∧ mightConcede c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyAllThreeSplitsWereNeeded
