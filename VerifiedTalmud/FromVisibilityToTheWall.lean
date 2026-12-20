import VerifiedTalmud.Catalog
/-! 21b:7–8, 21b:9–10, 21b:11, 21b:12–13, 21b:15. Compare second tithe at a visible site under the Shiloh test with Jerusalem’s wall test. Visibility makes the difference outside the wall. For the Others, passing the year by itself does not disqualify the firstborn. Compare this result to a proposed rule imposing a year cutoff. Apply the Rabbis’ reading of year by year to eliminate age as a disqualification. Restoring the otherwise eligible older case is sufficient. The Others use consecutive days across the year boundary. The Rabbis derive the duration by comparison with the breast. Number days consecutively and take b as the first day of the new year. The offspring, substitute and case of a deceased owner are unconditional. For the remaining cases as listed, distinguish whether the owners have already obtained atonement. -/
namespace Talmud.FromVisibilityToTheWall
open Catalog

def paragraph7 : List String := ["מאי", "קשיא", "ליה", "דקאמר", "יכול", "אמרת", "הואיל", "ותנן", "אין", "בין", "שילה", "לירושלים", "אלא", "שבשילה", "אוכלין", "קדשים", "קלים", "ומעשר", "שני", "בכל", "הרואה", "ובירושלים", "לפנים", "מן", "החומה"]
def paragraph8 : List String := ["(וכן)", "קדשי", "קדשים", "לפנים", "מן", "הקלעים", "מהו", "דתימא", "בירושלים", "ליתי", "מעשר", "שני", "בכל", "הרואה", "קמ\"ל"]
def paragraph9 : List String := ["אחרים", "אומרים", "יכול", "יהא", "בכור", "שעברה", "שנתו", "כפסולי", "המוקדשין", "ויפסל"]
def paragraph10 : List String := ["תלמוד", "לומר", "מעשר", "דגנך", "ותירושך", "ויצהרך", "מקיש", "בכור", "למעשר", "מה", "מעשר", "אינו", "נפסל", "משנה", "לחבירתה", "אף", "בכור", "אינו", "נפסל", "משנה", "לחבירתה"]
def paragraph11 : List String := ["ולרבנן", "דמפקי", "להו", "לטעמא", "אחרינא", "משנה", "לחבירתה", "מנא", "להו", "נפקא", "להו", "(דברים", "טו,", "כ)", "מלפני", "ה'", "אלהיך", "תאכלנו", "שנה", "בשנה", "לימד", "על", "הבכור", "שאינו", "נפסל", "משנה", "לחברתה"]
def paragraph12 : List String := ["ולאחרים", "לפני", "ה'", "אלהיך", "תאכלנו", "שנה", "בשנה", "מאי", "דרשי", "ביה", "מיבעי", "ליה", "לכדתניא", "יום", "אחד", "משנה", "זו", "ויום", "אחד", "משנה", "אחרת", "לימד", "על", "הבכור", "שנאכל", "לשני", "ימים", "ולילה", "אחד"]
def paragraph13 : List String := ["ורבנן", "דנאכל", "לב'", "ימים", "ולילה", "אחד", "מנא", "להו", "אמר", "קרא", "(במדבר", "יח,", "יח)", "יהיה", "לך", "כחזה", "התנופה:"]
def paragraph15 : List String := ["מתני׳", "ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו", "ושעיברה", "שנתה", "ושאבדה", "ונמצאת", "בעלת", "מום", "אם", "משכפרו", "הבעלים", "תמות", "ואינה", "עושה", "תמורה"]
def context21bp5 : List String := ["בן", "עזאי", "אומר", "יכול", "מעלה", "את", "מעשר", "שני", "ויאכלנו", "בכל", "הרואה", "ודין", "הוא", "בכור", "טעון", "הבאת", "מקום", "ומעשר", "טעון", "הבאת", "מקום", "מה", "בכור", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה", "אף", "מעשר", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה"]
def context21bp6 : List String := ["מה", "לבכור", "שכן", "טעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח", "תאמר", "במעשר", "דלא", "ת\"ל", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "ותירושך", "ויצהרך", "ובכורות", "בקרך", "וצאנך", "מקיש", "מעשר", "לבכור", "מה", "בכור", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה", "אף", "מעשר", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph15

def permissible (jerusalem inside visible : Bool) :=
  if jerusalem then inside else visible
def elapsed (withinYear validOtherwise : Bool) := withinYear && validOtherwise
def toDie (categorical atoned : Bool) := categorical || atoned

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((context21bp5.drop 0).take 3 = ["בן", "עזאי", "אומר"]) else
  false

theorem changingPlaces (i : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context21bp6.drop 24).take 3 = ["מקיש", "מעשר", "לבכור"] ∧
     (words.drop 12).take 9 = ["אלא", "שבשילה", "אוכלין", "קדשים", "קלים", "ומעשר", "שני", "בכל", "הרואה"] ∧
     (words.drop 31).take 8 = ["מהו", "דתימא", "בירושלים", "ליתי", "מעשר", "שני", "בכל", "הרואה"]) ∧
    (permissible false i true ≠ permissible true i true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem olderFirstborn (within ok : Bool) :
    ((words.drop 42).take 5 = ["יכול", "יהא", "בכור", "שעברה", "שנתו"] ∧
     (words.drop 65).take 6 = ["אף", "בכור", "אינו", "נפסל", "משנה", "לחבירתה"]) ∧
    (elapsed within ok ≠ ok ↔ within = false ∧ ok = true) := by
  refine ⟨by decide, ?_⟩
  cases within <;> cases ok <;> decide

theorem anotherProof (y ok : Bool) :
    ((words.drop 91).take 7 = ["לימד", "על", "הבכור", "שאינו", "נפסל", "משנה", "לחברתה"]) ∧
    ((elapsed y ok || (!y && ok)) = ok) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases ok <;> decide

theorem twoCalendarDays (d b : Nat) :
    ((words.drop 111).take 8 = ["יום", "אחד", "משנה", "זו", "ויום", "אחד", "משנה", "אחרת"] ∧
     (words.drop 140).take 4 = ["יהיה", "לך", "כחזה", "התנופה:"]) ∧
    (d < b ∧ b ≤ d+1 ↔ d+1 = b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem fiveSinOfferings (c : Bool) :
    ((words.drop 145).take 8 = ["ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו"]) ∧
    (toDie c true ≠ toDie c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FromVisibilityToTheWall
