import VerifiedTalmud.Catalog
/-! 24a:5, 24a:15. In Rabbi Meir’s analogy, the discussion locates the exclusion in the context of sightings. When each counted day has an episode, three episodes can suffice without three separate days. Fix three distinct incident dates. Classifying the ox allows a joint appearance. A requirement of three separate warnings to the person would exclude it and complicate a shared plan. Test timing alone. -/
namespace Talmud.CountingEpisodesAndDays
open Catalog

def paragraph5 : List String := ["ומה", "ראית", "מסתברא", "קאי", "בראיות", "ממעט", "ראיות", "קאי", "בראיות", "ממעט", "ימים"]
def paragraph15 : List String := ["אי", "אמרת", "לייעודי", "תורא", "שפיר"]
def context24ap7 : List String := ["אמר", "רב", "נחמן", "אמר", "רב", "אדא", "בר", "אהבה", "הלכה", "כר'", "יהודה", "במועד", "שהרי", "ר'", "יוסי", "מודה", "לו", "והלכה", "כרבי", "מאיר", "בתם", "שהרי", "ר'", "יוסי", "מודה", "לו"]
def context24ap2 : List String := ["אמר", "להן", "הרי", "הוא", "אומר", "(ויקרא", "טו,", "ג)", "וזאת", "תהיה", "טמאתו", "בזובו", "תלה", "הכתוב", "את", "הזב", "בראיות", "ואת", "הזבה", "בימים"]
def context24ap12 : List String := ["העידוהו", "שנים", "בראשונה", "ושנים", "בשניה", "ושנים", "בשלישית", "הרי", "כאן", "שלש", "עדיות", "והן", "עדות", "אחת", "להזמה"]
def context24bp1 : List String := ["אלא", "אי", "אמרת", "לייעודי", "גברא", "לימרו", "הנך", "קמאי", "אנן", "מי", "הוה", "ידעינן", "דבתר", "שלשה", "יומי", "אתו", "הני", "ומייעדי", "ליה"]
def words : List String := paragraph5 ++ paragraph15

def enough (n : Nat) := 3 ≤ n
def testimony (dates hearings : Nat) (aimedAtOx : Bool) := enough dates ∧ (aimedAtOx ∨ enough hearings)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context24ap7.drop 18).take 2 = ["כרבי", "מאיר"]) else
  false

theorem counts (days episodes : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (context24ap2.drop 12).take 8 = ["תלה", "הכתוב", "את", "הזב", "בראיות", "ואת", "הזבה", "בימים"] ∧
     (words.drop 2).take 5 = ["מסתברא", "קאי", "בראיות", "ממעט", "ראיות"]) ∧
    (days ≤ episodes → ((enough episodes ∧ ¬ enough days) ↔ days < 3 ∧ 3 ≤ episodes) ∧ (enough days → enough episodes)) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem warning :
    ((context24ap12.drop 7).take 8 = ["הרי", "כאן", "שלש", "עדיות", "והן", "עדות", "אחת", "להזמה"] ∧
     (context24bp1.drop 8).take 4 = ["אנן", "מי", "הוה", "ידעינן"] ∧
     (words.drop 11).take 5 = ["אי", "אמרת", "לייעודי", "תורא", "שפיר"]) ∧
    (testimony 3 1 true ∧ ¬ testimony 3 1 false ∧ testimony 3 3 false) := by
  refine ⟨by decide, ?_⟩
  unfold testimony enough
  decide

end Talmud.CountingEpisodesAndDays
