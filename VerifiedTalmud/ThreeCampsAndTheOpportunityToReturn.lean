import VerifiedTalmud.Catalog
/-! 42b:1–2, 42b:3–4, 42b:5–8, 42b:9–11, 42b:12–14. The Mishnah describes a signal to pause proceedings outside the court. Test the person’s own substantial claim in the fourth and fifth examples, with no automatic rejection from the prior count. If the court itself sits beyond all three camps, that distance alone no longer guarantees separation from the court. The passage includes opportunity for rescue among the reasons. Start with one camp. Credit an additional boundary to the communal bull and another to the ashes. Applying the shared expression gives three only when both increments are retained. Outside slaughter supplies one boundary. The burnt bulls supply three, so the choice changes the required distance by two boundaries. Give decisive weight to going outside as a condition for proper performance. Five is a convenient encoding of priority over the four listed competing similarities, not a numerical rule in the text. -/
namespace Talmud.ThreeCampsAndTheOpportunityToReturn
open Catalog

def paragraph1 : List String := ["מתני׳", "נגמר", "הדין", "מוציאין", "אותו", "לסוקלו", "בית", "הסקילה", "היה", "חוץ", "לבית", "דין", "שנאמר", "(ויקרא", "כד,", "יד)", "הוצא", "את", "המקלל"]
def paragraph2 : List String := ["אחד", "עומד", "על", "פתח", "בית", "דין", "והסודרין", "בידו", "וסוס", "רחוק", "ממנו", "כדי", "שיהא", "רואהו", "אומר", "אחד", "יש", "ללמד", "עליו", "זכות", "הלה", "מניף", "בסודרין", "והסוס", "רץ", "ומעמידן", "ואפילו", "הוא", "אומר", "יש", "לי", "ללמד", "על", "עצמי", "זכות", "מחזירין", "אותו", "אפילו", "ארבע", "וחמש", "פעמים", "ובלבד", "שיש", "ממש", "בדבריו:"]
def paragraph3 : List String := ["גמ׳", "ובית", "הסקילה", "חוץ", "לב\"ד", "הוה", "ותו", "לא", "והא", "תניא", "בית", "הסקילה", "היה", "חוץ", "לשלש", "מחנות"]
def paragraph4 : List String := ["אין", "כדקאמרת", "והא", "דקתני", "הכי", "נפקא", "מינה", "דאי", "נפיק", "בי", "דינא", "ויתיב", "חוץ", "לשלש", "מחנות", "עבדינן", "בית", "הסקילה", "חוץ", "לב\"ד", "כי", "היכי", "דלא", "מיתחזי", "ב\"ד", "רוצחין", "א\"נ", "כי", "היכי", "דתיהוי", "ליה", "הצלה"]
def paragraph5 : List String := ["מנהני", "מילי", "דת\"ר", "הוצא", "את", "המקלל", "אל", "מחוץ", "למחנה", "חוץ", "לג'", "מחנות", "אתה", "אומר", "חוץ", "לג'", "מחנות", "או", "אינו", "אלא", "חוץ", "למחנה", "אחת", "נאמר", "כאן", "מחוץ", "למחנה", "ונאמר", "בפרים", "הנשרפין", "חוץ", "למחנה", "מה", "להלן", "חוץ", "לשלש", "מחנות", "אף", "כאן", "חוץ", "לשלש", "מחנות"]
def paragraph6 : List String := ["והתם", "מנלן", "דתנו", "רבנן", "(ויקרא", "ד,", "יב)", "והוציא", "את", "כל", "הפר", "אל", "מחוץ", "למחנה", "חוץ", "לשלש", "מחנות", "אתה", "אומר", "חוץ", "לשלש", "מחנות", "או", "אינו", "אלא", "חוץ", "למחנה", "אחת"]
def paragraph7 : List String := ["כשהוא", "אומר", "(ויקרא", "ד,", "יב)", "אל", "מחוץ", "למחנה", "בפר", "העדה", "שאין", "ת\"ל", "שהרי", "כבר", "נאמר", "(ויקרא", "ד,", "כא)", "ושרף", "אותו", "כאשר", "שרף", "את", "הפר", "הראשון", "ליתן", "לו", "מחנה", "שניה"]
def paragraph8 : List String := ["וכשהוא", "אומר", "(ויקרא", "ו,", "ד)", "אל", "מחוץ", "למחנה", "בדשן", "שאין", "ת\"ל", "שהרי", "כבר", "נאמר", "(ויקרא", "ד,", "יב)", "על", "שפך", "הדשן", "ישרף", "ליתן", "לו", "מחנה", "שלישית"]
def paragraph9 : List String := ["ולילף", "משחוטי", "חוץ", "מה", "להלן", "חוץ", "למחנה", "אחת", "אף", "כאן", "חוץ", "למחנה", "אחת"]
def paragraph10 : List String := ["מסתברא", "מפרים", "הנשרפין", "ה\"ל", "למילף"]
def paragraph11 : List String := ["שכן", "הוצא", "אל", "מחוץ", "למחנה", "מכשיר", "ומכפר"]
def paragraph12 : List String := ["אדרבה", "משחוטי", "חוץ", "ה\"ל", "למילף"]
def paragraph13 : List String := ["שכן", "אדם", "חוטא", "בנשמה", "פיגול"]
def paragraph14 : List String := ["מכשיר", "ממכשיר", "עדיף", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def eligibleReturn (_prior : Nat) (substantial : Bool) := substantial
def site (outsideCourt outsideCamps : Bool) := outsideCourt && outsideCamps
def boundaries (second third : Bool) := 1 + second.toNat + third.toNat
def weight (enabling : Bool) (otherSimilarities : Nat) := 5 * enabling.toNat + otherSimilarities

theorem returnForDefense (s : Bool) :
    ((words.drop 6).take 6 = ["בית", "הסקילה", "היה", "חוץ", "לבית", "דין"] ∧
     (words.drop 33).take 6 = ["אומר", "אחד", "יש", "ללמד", "עליו", "זכות"] ∧
     (words.drop 56).take 8 = ["אפילו", "ארבע", "וחמש", "פעמים", "ובלבד", "שיש", "ממש", "בדבריו:"]) ∧
    (eligibleReturn 4 s = eligibleReturn 5 s ∧ eligibleReturn 5 s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem bothDistances (c : Bool) :
    ((words.drop 77).take 3 = ["חוץ", "לשלש", "מחנות"] ∧
     (words.drop 87).take 8 = ["דאי", "נפיק", "בי", "דינא", "ויתיב", "חוץ", "לשלש", "מחנות"] ∧
     (words.drop 107).take 5 = ["כי", "היכי", "דתיהוי", "ליה", "הצלה"]) ∧
    (site c true = c ∧ site c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem count (b a : Bool) :
    ((words.drop 135).take 4 = ["נאמר", "כאן", "מחוץ", "למחנה"] ∧
     (words.drop 161).take 7 = ["והוציא", "את", "כל", "הפר", "אל", "מחוץ", "למחנה"] ∧
     (words.drop 207).take 4 = ["ליתן", "לו", "מחנה", "שניה"] ∧
     (words.drop 232).take 4 = ["ליתן", "לו", "מחנה", "שלישית"]) ∧
    (boundaries b a = 3 ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem alternative  :
    ((words.drop 236).take 3 = ["ולילף", "משחוטי", "חוץ"] ∧
     (words.drop 249).take 3 = ["מסתברא", "מפרים", "הנשרפין"] ∧
     (words.drop 254).take 7 = ["שכן", "הוצא", "אל", "מחוץ", "למחנה", "מכשיר", "ומכפר"]) ∧
    (boundaries true true - boundaries false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem priority (n m : Nat) :
    ((words.drop 261).take 3 = ["אדרבה", "משחוטי", "חוץ"] ∧
     (words.drop 266).take 5 = ["שכן", "אדם", "חוטא", "בנשמה", "פיגול"] ∧
     (words.drop 271).take 4 = ["מכשיר", "ממכשיר", "עדיף", "ליה"]) ∧
    (n ≤ 4 → weight false n < weight true m) := by
  refine ⟨by decide, ?_⟩
  simp [weight]; omega

end Talmud.ThreeCampsAndTheOpportunityToReturn
