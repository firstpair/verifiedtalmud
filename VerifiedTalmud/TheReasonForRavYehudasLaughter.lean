import VerifiedTalmud.Catalog
/-! 17a:7. The preceding account identifies Rav Yehuda as the respondent. His own explanation rules out mockery even though the scholar took the laughter personally. He describes joy at having resisted flattering even a scholar of this stature. The flags record the motives asserted in the reply. -/
namespace Talmud.TheReasonForRavYehudasLaughter
open Catalog

def words : List String := ["אמר", "ליה", "לא", "מסתייך", "דשמתיה", "לההוא", "גברא", "אלא", "אחוכי", "נמי", "חייך", "בי", "א\"ל", "לאו", "בדידך", "מחייכנא", "אלא", "דכי", "אזלינא", "לההוא", "עלמא", "בדיחא", "דעתאי", "דאפילו", "לגברא", "כוותך", "לא", "חניפי", "ליה"]

abbrev account732 (mockery flattery joy : Bool) := !mockery && !flattery && joy

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 1 = ["א\"ל"]) else
  false

theorem textualCase (f j : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 3 = ["לאו", "בדידך", "מחייכנא"]) ∧
    (account732 true f j = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases j <;> decide

theorem consequence (f j : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 13 = ["אלא", "דכי", "אזלינא", "לההוא", "עלמא", "בדיחא", "דעתאי", "דאפילו", "לגברא", "כוותך", "לא", "חניפי", "ליה"]) ∧
    (account732 false f j = true ↔ f = false ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases j <;> decide

end Talmud.TheReasonForRavYehudasLaughter
