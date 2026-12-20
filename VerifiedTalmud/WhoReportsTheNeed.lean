import VerifiedTalmud.Catalog
/-! 83a:8, 83a:10, 83a:13, 83a:15, 83a:16–17. In the branch where the patient reports need, use the reconstructed reading connected with Rabbi Yannai. Count dissent alone and distinguish the absence of a pair from the absence of all experts. For an affirmative report substitute the unrestricted rule even with a hundred dissenters. The result is a comparison of the two readings of the mishna. Following Rabbi Matya ben Ḥarash’s principle of possible danger, keep presence, life and identity unresolved at first. In the binary observation model, neither an unknown status nor a finding of life is confirmation of death. Restrict the comparison to the two enumerated alternatives and untithed produce. No relative ranking of carrion against seventh-year produce is asserted. Use Rabba’s preliminary check for the availability of ordinary food through separation. Only in its absence do the rankings of untithed produce and teruma govern. -/
namespace Talmud.WhoReportsTheNeed
open Catalog

def paragraph8 : List String := ["והא", "מדקתני", "סיפא", "ואם", "אין", "שם", "בקיאין", "מאכילין", "אותו", "על", "פי", "עצמו", "מכלל", "דרישא", "דאמר", "צריך", "חסורי", "מיחסרא", "והכי", "קתני", "בד\"א", "דאמר", "לא", "צריך", "אני", "אבל", "אמר", "צריך", "אני", "אין", "שם", "בקיאין", "תרי", "אלא", "חד", "דאמר", "לא", "צריך", "מאכילין", "אותו", "על", "פי", "עצמו"]
def paragraph10 : List String := ["תנן", "אם", "אין", "שם", "בקיאין", "מאכילין", "אותו", "ע\"פ", "עצמו", "טעמא", "דליכא", "בקיאין", "הא", "איכא", "בקיאין", "לא", "ה\"ק", "בד\"א", "דאמר", "לא", "צריך", "אני", "אבל", "אמר", "צריך", "אני", "אין", "שם", "בקיאין", "כלל", "מאכילין", "אותו", "ע\"פ", "עצמו", "שנאמר", "לב", "יודע", "מרת", "נפשו"]
def paragraph13 : List String := ["מי", "שנפלה", "עליו", "מפולת", "ספק", "הוא", "שם", "ספק", "אינו", "שם", "ספק", "חי", "ספק", "מת", "ספק", "כותי", "ספק", "ישראל", "מפקחין", "עליו", "את", "הגל", "מצאוהו", "חי", "מפקחין", "ואם", "מת", "יניחוהו"]
def paragraph15 : List String := ["ת\"ר", "מי", "שאחזו", "בולמוס", "מאכילין", "אותו", "הקל", "הקל", "טבל", "ונבילה", "מאכילין", "אותו", "נבילה", "טבל", "ושביעית", "שביעית"]
def paragraph16 : List String := ["טבל", "ותרומה", "תנאי", "היא", "דתניא", "מאכילין", "אותו", "טבל", "ואין", "מאכילין", "אותו", "תרומה", "בן", "תימא", "אומר", "תרומה", "ולא", "טבל", "אמר", "רבה", "היכא", "דאפשר", "בחולין", "דכולי", "עלמא", "לא", "פליגי", "דמתקנינן", "ליה", "ומספינן", "ליה"]
def paragraph17 : List String := ["כי", "פליגי", "בדלא", "אפשר", "בחולין", "מר", "סבר", "טבל", "חמור", "ומר", "סבר", "תרומה", "חמורה", "מר", "סבר", "טבל", "חמור", "אבל", "תרומה", "חזיא", "לכהן", "ומר", "סבר", "תרומה", "חמורה", "אבל", "טבל", "אפשר", "לתקוניה"]
def context83ap2 : List String := ["חולה", "מאכילין", "אותו", "על", "פי", "בקיאין", "אמר", "ר'", "ינאי", "חולה", "אומר", "צריך", "ורופא", "אומר", "אינו", "צריך", "שומעין", "לחולה", "מ\"ט", "(משלי", "יד,", "י)", "לב", "יודע", "מרת", "נפשו", "פשיטא", "מהו", "דתימא", "רופא", "קים", "ליה", "טפי", "קמ\"ל"]
def context83ap9 : List String := ["מר", "בר", "רב", "אשי", "אמר", "כל", "היכא", "דאמר", "צריך", "אני", "אפי'", "איכא", "מאה", "דאמרי", "לא", "צריך", "לדידיה", "שמעינן", "שנאמר", "לב", "יודע", "מרת", "נפשו"]
def context83ap12 : List String := ["ועוד", "אמר", "ר'", "מתיא", "בן", "חרש", "החושש", "בגרונו", "מטילין", "לו", "סם", "בתוך", "פיו", "בשבת", "מפני", "שהוא", "ספק", "נפשות", "וכל", "ספק", "נפשות", "דוחה", "את", "השבת"]
def words : List String := paragraph8 ++ paragraph10 ++ paragraph13 ++ paragraph15 ++ paragraph16 ++ paragraph17

inductive Food where
  | ordinary | untithed | teruma | carrion | seventh
  deriving DecidableEq
def firstReading (saysNeed : Bool) (opposed : Nat) := saysNeed && decide (opposed < 2)
def fallback (possible preferTeruma : Bool) : Food :=
  if possible then .ordinary else if preferTeruma then .teruma else .untithed
def choose (other : Food) : Food :=
  if other = .carrion || other = .seventh then other else .untithed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context83ap2.drop 8).take 1 = ["ינאי"]) else
  if p = «mar-b-rav-ashi» then decide ((context83ap9.drop 0).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rabbi-mattia-b-heresh» then decide ((context83ap12.drop 3).take 3 = ["מתיא", "בן", "חרש"]) else
  if p = «yehudah-b-tema» then decide ((words.drop 138).take 2 = ["בן", "תימא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 144).take 2 = ["אמר", "רבה"]) else
  false

theorem oneDissent (n : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 29).take 9 = ["אין", "שם", "בקיאין", "תרי", "אלא", "חד", "דאמר", "לא", "צריך"]) ∧
    ((firstReading true n = true ∧ 0 < n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [firstReading] <;> omega

theorem evenAHundred (n : Nat) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 65).take 8 = ["אבל", "אמר", "צריך", "אני", "אין", "שם", "בקיאין", "כלל"] ∧
     (words.drop 78).take 4 = ["לב", "יודע", "מרת", "נפשו"]) ∧
    ((firstReading true n ≠ true ↔ 2 ≤ n) ∧ firstReading true 100 = false) := by
  refine ⟨by decide, ?_⟩
  simp [firstReading] <;> omega

theorem fallOfRubble (known alive : Bool) :
    (inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 86).take 10 = ["ספק", "הוא", "שם", "ספק", "אינו", "שם", "ספק", "חי", "ספק", "מת"] ∧
     (words.drop 104).take 6 = ["מצאוהו", "חי", "מפקחין", "ואם", "מת", "יניחוהו"]) ∧
    ((!(known && !alive)) = true ↔ known = false ∨ alive = true) := by
  refine ⟨by decide, ?_⟩
  cases known <;> cases alive <;> decide

theorem firstComparisons :
    ((words.drop 116).take 2 = ["הקל", "הקל"] ∧
     (words.drop 118).take 8 = ["טבל", "ונבילה", "מאכילין", "אותו", "נבילה", "טבל", "ושביעית", "שביעית"]) ∧
    (choose .carrion = .carrion ∧ choose .seventh = .seventh ∧ choose .carrion ≠ choose .seventh) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whenTheDisputeApplies (p : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 138).take 6 = ["בן", "תימא", "אומר", "תרומה", "ולא", "טבל"] ∧
     (words.drop 157).take 5 = ["כי", "פליגי", "בדלא", "אפשר", "בחולין"]) ∧
    (fallback p false ≠ fallback p true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhoReportsTheNeed
