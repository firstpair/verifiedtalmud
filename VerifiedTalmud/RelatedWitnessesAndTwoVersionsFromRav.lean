import VerifiedTalmud.Catalog
/-! 28a:3–4, 28a:5–6, 28a:10, 28a:18–19, 28a:23, 28a:32. Distinguish testimony about each other from acting together for outsiders. A reading limited to mutual testimony can establish the former without touching the latter. Both witnesses must be exposed. The first alone matters to the joint result only if the second is also exposed. Rava objects that dependence alone does not locate the source of the incriminating evidence, which comes from outsiders. Compare excluding related testimony about each other with also excluding the pair acting for a third party. Use Rabbi Ḥiyya’s eight roots. Adding an extra position at each root raises the count from twenty-four to thirty-two. Spousal equivalence explains the choice of wording without proving an extra category. In the proposed construction a second generation son-in-law moves into a pairing that Rav permits. The next reply changes the tannaitic basis to Rabbi Elazar’s list. Compare precisely the step producing the problematic third-to-second pairing. The question put to Rav continues after his arrival to buy parchment. In Sura trace the relation through the husband’s identification with his wife, in Pumbedita through the wife’s identification with her husband. Either route supplies the link in this case. -/
namespace Talmud.RelatedWitnessesAndTwoVersionsFromRav
open Catalog

def paragraph3 : List String := ["בנים", "לבנים", "מנלן"]
def paragraph4 : List String := ["א\"כ", "ליכתוב", "קרא", "לא", "יומתו", "אבות", "על", "בן", "מאי", "בנים", "דאפילו", "בנים", "להדדי"]
def paragraph5 : List String := ["אשכחן", "בנים", "להדדי", "בנים", "לעלמא", "מנלן"]
def paragraph6 : List String := ["אמר", "רמי", "בר", "חמא", "סברא", "הוא", "כדתניא", "אין", "העדים", "נעשין", "זוממין", "עד", "שיזומו", "שניהן", "ואי", "ס\"ד", "בנים", "לעלמא", "כשרין", "נמצא", "עד", "זומם", "נהרג", "בעדות", "אחיו"]
def paragraph10 : List String := ["אלא", "א\"כ", "ליכתוב", "קרא", "ובן", "על", "אבות", "אי", "נמי", "הם", "על", "אבות", "מאי", "ובנים", "אפילו", "בנים", "לעלמא"]
def paragraph18 : List String := ["מאי", "חתנו", "דקתני", "במתניתין", "חתן", "בנו"]
def paragraph19 : List String := ["וליתני", "בן", "בנו"]
def paragraph23 : List String := ["אי", "הכי", "הוה", "ליה", "שלישי", "בשני", "ורב", "אכשר", "שלישי", "בשני"]
def paragraph32 : List String := ["רב", "איקלע", "למזבן"]
def context28ap7 : List String := ["אמר", "ליה", "רבא", "וליטעמיך", "הא", "דתנן", "שלשה", "אחין", "וא'", "מצטרף", "עמהן", "הרי", "אלו", "ג'", "עדיות", "והן", "עדות", "אחת", "להזמה"]
def context28ap9 : List String := ["אלא", "הזמה", "מעלמא", "קאתי", "ה\"נ", "הזמה", "מעלמא", "קאתי"]
def context28ap21 : List String := ["ואלא", "הא", "דתני", "רבי", "חייא", "שמונה", "אבות", "שהן", "עשרים", "וארבעה", "הני", "תלתין", "ותרתין", "הוי"]
def context28ap24 : List String := ["אלא", "רב", "דאמר", "כרבי", "אלעזר", "דתניא", "רבי", "אלעזר", "אומר", "כשם", "שאחי", "אבא", "לא", "יעיד", "לי", "הוא", "ובנו", "וחתנו", "כך", "בן", "אחי", "אבא", "לא", "יעיד", "לי", "הוא", "ובנו", "וחתנו"]
def context28ap20 : List String := ["מילתא", "אגב", "אורחיה", "קמ\"ל", "דבעל", "כאשתו"]
def context28bp1 : List String := ["גוילי", "בעו", "מיניה", "מהו", "שיעיד", "אדם", "באשת", "חורגו"]
def context28bp2 : List String := ["בסורא", "אמרי", "בעל", "כאשתו"]
def context28bp3 : List String := ["בפומבדיתא", "אמרי", "אשה", "כבעלה", "דאמר", "רב", "הונא", "אמר", "רב", "(נחמן)", "מניין", "שהאשה", "כבעלה", "דכתיב", "(ויקרא", "יח,", "יד)", "ערות", "אחי", "אביך", "לא", "תגלה", "אל", "אשתו", "לא", "תקרב", "דודתך", "היא", "והלא", "אשת", "דודו", "היא", "מכלל", "דאשה", "כבעלה:"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph10 ++ paragraph18 ++ paragraph19 ++ paragraph23 ++ paragraph32

def rejected (aboutEach otherCase mutualOnly : Bool) :=
  aboutEach || (otherCase && !mutualOnly)
def exposed (one two : Bool) := one && two
def admittedPair (x y : Nat) := decide (x = 3 ∧ y = 2)
def linkedBySpouse (husbandRule wifeRule : Bool) := husbandRule || wifeRule

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 23).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((context28ap7.drop 2).take 2 = ["רבא", "וליטעמיך"]) else
  if p = «rabbi-chiyya» then decide ((context28ap21.drop 3).take 2 = ["רבי", "חייא"]) else
  if p = «rav» then decide ((words.drop 79).take 2 = ["ורב", "אכשר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context28ap24.drop 5).take 4 = ["דתניא", "רבי", "אלעזר", "אומר"]) else
  false

theorem mutualTestimony (m : Bool) :
    ((words.drop 0).take 3 = ["בנים", "לבנים", "מנלן"] ∧
     (words.drop 11).take 5 = ["מאי", "בנים", "דאפילו", "בנים", "להדדי"]) ∧
    (rejected true false m = true ∧ rejected false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem jointCondition (b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (context28ap9.drop 1).take 3 = ["הזמה", "מעלמא", "קאתי"] ∧
     (words.drop 19).take 3 = ["בנים", "לעלמא", "מנלן"] ∧
     (words.drop 29).take 7 = ["אין", "העדים", "נעשין", "זוממין", "עד", "שיזומו", "שניהן"]) ∧
    (exposed true b ≠ exposed false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem secondPlural (a o : Bool) :
    ((words.drop 59).take 5 = ["מאי", "ובנים", "אפילו", "בנים", "לעלמא"]) ∧
    (rejected a o true ≠ rejected a o false ↔ a = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem expandedList (n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (context28ap20.drop 4).take 2 = ["דבעל", "כאשתו"] ∧
     (words.drop 68).take 2 = ["חתן", "בנו"] ∧
     (words.drop 70).take 3 = ["וליתני", "בן", "בנו"]) ∧
    (8*3 = 24 ∧ 8*(3+n) = 24+8*n ∧ (8*(3+n) = 32 ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem generation (x y : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 77).take 6 = ["שלישי", "בשני", "ורב", "אכשר", "שלישי", "בשני"]) ∧
    ((admittedPair (x+1) y = true ∧ admittedPair x y = false) ↔ x = 2 ∧ y = 2) := by
  refine ⟨by decide, ?_⟩
  simp [admittedPair] <;> omega

theorem routes :
    (inPassage «rav» = true ∧
     (context28bp1.drop 3).take 5 = ["מהו", "שיעיד", "אדם", "באשת", "חורגו"] ∧
     (context28bp2.drop 0).take 4 = ["בסורא", "אמרי", "בעל", "כאשתו"] ∧
     (context28bp3.drop 0).take 4 = ["בפומבדיתא", "אמרי", "אשה", "כבעלה"] ∧
     (words.drop 83).take 3 = ["רב", "איקלע", "למזבן"]) ∧
    (linkedBySpouse true false = linkedBySpouse false true ∧ linkedBySpouse true false ≠ linkedBySpouse false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelatedWitnessesAndTwoVersionsFromRav
