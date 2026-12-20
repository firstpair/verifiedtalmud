import VerifiedTalmud.Catalog
/-! 114a:1, 114a:2, 114a:3, 114a:4–6, 114a:7, 114a:8, 114a:15–17, 114a:18–19. Rabbi Ami and Rabbi Asi are named without individual assignment. Use cooking and eating in that order. The first report fixes no added eating sanction. Extending that conclusion back to cooking determines its disputed coordinate. The second version fixes the cooking sanction. An inference from the wording for cooking now supplies the sanction for eating if the two are linked. The third proposal separates the subjects. Cook yes and eat no is the unique pair common to the first two models, obtained without transporting a sanction between acts. The first flag means qualifying material in this test. Among the qualifying cases an existing prohibition makes the answer depend on whether another can attach. Material excluded at the outset remains outside either outcome. In Reish Lakish’s explanation whey is assimilated to milk for preparing seeds to receive impurity alone. Use the flag for that context as opposed to cooking. The difference from milk is confined to cooking. Rav Ashi points to a separate parent-offspring rule present in the original case. In a single-source argument that unremoved distinction can block an inference even with a common ground. Test a common basis and an alleged distinguishing feature of both precedents. If the proposed feature holds for only one source it cannot defeat the combined reasoning. This isolates that step of the stated analogy. The reply concedes the older case may be reached from the mother and a cow. With a common ground and no shared defeating distinction the two-source rule succeeds regardless of which source lacks the feature. The following side then asks about the animal’s own milk. -/
namespace Talmud.ThreeWaysToReadTheDisagreement
open Catalog

def paragraph1 : List String := ["כיון", "דעל", "אכילה", "לא", "לקי", "אבישול", "נמי", "לא", "לקי"]
def paragraph2 : List String := ["ואיכא", "דאמרי", "אבישול", "כולי", "עלמא", "לא", "פליגי", "דלקי", "כי", "פליגי", "אאכילה", "מאן", "דאמר", "אינו", "לוקה", "דהא", "אין", "איסור", "חל", "על", "איסור", "ומאן", "דאמר", "לוקה", "להכי", "אפקה", "רחמנא", "לאכילה", "בלשון", "בישול", "כיון", "דאבישול", "לקי", "אאכילה", "נמי", "לקי"]
def paragraph3 : List String := ["ואיבעית", "אימא", "מר", "אמר", "חדא", "ומר", "אמר", "חדא", "ולא", "פליגי"]
def paragraph4 : List String := ["מיתיבי", "המבשל", "במי", "חלב", "פטור", "דם", "שבשלו", "בחלב", "פטור", "העצמות", "והגידים", "והקרנים", "והטלפים", "שבשלן", "בחלב", "פטור"]
def paragraph5 : List String := ["הפגול", "והנותר", "והטמא", "שבשלן", "בחלב", "חייב"]
def paragraph6 : List String := ["האי", "תנא", "סבר", "איסור", "חל", "על", "איסור"]
def paragraph7 : List String := ["המבשל", "במי", "חלב", "פטור", "מסייע", "ליה", "לריש", "לקיש", "דתנן", "מי", "חלב", "הרי", "הן", "כחלב", "והמוחל", "הרי", "הוא", "כשמן", "אמר", "ריש", "לקיש", "לא", "שנו", "אלא", "להכשיר", "את", "הזרעים", "אבל", "לענין", "בישול", "בשר", "בחלב", "מי", "חלב", "אינו", "כחלב"]
def paragraph8 : List String := ["תנו", "רבנן", "בחלב", "אמו", "אין", "לי", "אלא", "בחלב", "אמו", "בחלב", "פרה", "ורחל", "מנין"]
def paragraph15 : List String := ["אשכחן", "אחותו", "גדולה", "אחותו", "קטנה", "מנין", "אתיא", "מביניא"]
def paragraph16 : List String := ["מהי", "תיתי", "תיתי", "מאמו", "מה", "לאמו", "שכן", "נאסרה", "עמו", "בשחיטה", "אחותו", "גדולה", "תוכיח", "מה", "לאחותו", "גדולה", "שלא", "נכנסה", "עמו", "לדיר", "להתעשר", "אמו", "תוכיח"]
def paragraph17 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהוא", "בשר", "ואסור", "לבשל", "בחלב", "אף", "אני", "אביא", "אחותו", "קטנה", "שהוא", "בשר", "ואסור", "לבשל", "בחלב"]
def paragraph18 : List String := ["אי", "הכי", "אחותו", "גדולה", "נמי", "תיתי", "מביניא"]
def paragraph19 : List String := ["אין", "הכי", "נמי", "אלא", "בחלב", "אמו", "למה", "לי", "מבעי", "ליה", "לכדתניא", "בחלב", "אמו", "אין", "לי", "אלא", "בחלב", "אמו"]
def context113bp13 : List String := ["אתמר", "המבשל", "חלב", "בחלב", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "לוקה", "וחד", "אמר", "אינו", "לוקה", "לימא", "בהא", "קמיפלגי", "דמ\"ד", "לוקה", "קסבר", "איסור", "חל", "על", "איסור", "ומאן", "דאמר", "אינו", "לוקה", "קסבר", "אין", "איסור", "חל", "על", "איסור"]
def context114ap11 : List String := ["אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא", "מהיכא", "קא", "מייתית", "לה", "מאמו", "מה", "לאמו", "שכן", "נאסרה", "עמו", "בשחיטה", "תאמר", "בפרה", "שלא", "נאסרה", "עמו", "בשחיטה", "תלמוד", "לומר", "בחלב", "אמו"]
def context113bp14 : List String := ["לא", "דכ\"ע", "אין", "איסור", "חל", "על", "איסור", "אאכילה", "דכ\"ע", "לא", "פליגי", "דלא", "לקי", "כי", "פליגי", "אבשול", "מ\"ד", "לוקה", "חד", "איסורא", "הוא", "ומ\"ד", "אינו", "לוקה", "להכי", "אפקה", "רחמנא", "לאכילה", "בלשון", "בישול"]
def context114ap9 : List String := ["אמרת", "קל", "וחומר", "ומה", "אמו", "שלא", "נאסרה", "עמו", "בהרבעה", "נאסרה", "עמו", "בבשולו", "פרה", "ורחל", "שנאסרו", "עמו", "בהרבעה", "אינו", "דין", "שנאסרו", "עמו", "בבשולו", "תלמוד", "לומר", "בחלב", "אמו"]
def context114ap14 : List String := ["והא", "למה", "לי", "קרא", "הא", "אתיא", "ליה", "אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא", "מהיכא", "קא", "מייתית", "לה", "מאמו", "מה", "לאמו", "שכן", "נאסרה", "עמו", "בשחיטה", "תאמר", "באחותו", "גדולה", "שלא", "נאסרה", "עמו", "בשחיטה", "תלמוד", "לומר", "בחלב", "אמו"]
def context114bp1 : List String := ["היא", "עצמה", "בחלבה", "מנין", "אמרת", "ק\"ו", "ומה", "במקום", "שלא", "נאסר", "פרי", "עם", "פרי", "בשחיטה", "נאסר", "פרי", "עם", "האם", "בשחיטה", "מקום", "שנאסר", "פרי", "עם", "פרי", "בבשול", "אינו", "דין", "שנאסר", "פרי", "עם", "האם", "בבשול", "ת\"ל", "בחלב", "אמו"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def sanctions (opposite linked : Bool) : Bool × Bool :=
  if opposite then (true,linked) else (!linked,false)
def extra (food prior cumulative : Bool) := food && (!prior || cumulative)
def extend (base oneGround otherGround : Bool) := base && !(oneGround && otherGround)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context113bp13.drop 4).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((context113bp13.drop 6).take 2 = ["ורבי", "אסי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 103).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-ashi» then decide ((context114ap11.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem firstVersion (link : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (context113bp14.drop 7).take 6 = ["אאכילה", "דכ\"ע", "לא", "פליגי", "דלא", "לקי"] ∧
     (words.drop 0).take 9 = ["כיון", "דעל", "אכילה", "לא", "לקי", "אבישול", "נמי", "לא", "לקי"]) ∧
    ((sanctions false link).2 = false ∧ ((sanctions false link).1 = true ↔ link = false)) := by
  refine ⟨by decide, ?_⟩
  cases link <;> decide

theorem reverse (link : Bool) :
    ((words.drop 11).take 6 = ["אבישול", "כולי", "עלמא", "לא", "פליגי", "דלקי"] ∧
     (words.drop 39).take 6 = ["כיון", "דאבישול", "לקי", "אאכילה", "נמי", "לקי"]) ∧
    ((sanctions true link).1 = true ∧ ((sanctions true link).2 = true ↔ link = true)) := by
  refine ⟨by decide, ?_⟩
  cases link <;> decide

theorem compatibility (a b : Bool) :
    ((words.drop 47).take 8 = ["מר", "אמר", "חדא", "ומר", "אמר", "חדא", "ולא", "פליגי"]) ∧
    (sanctions false a = sanctions true b ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem priorRestriction (food prior : Bool) :
    ((words.drop 56).take 4 = ["המבשל", "במי", "חלב", "פטור"] ∧
     (words.drop 71).take 6 = ["הפגול", "והנותר", "והטמא", "שבשלן", "בחלב", "חייב"] ∧
     (words.drop 77).take 7 = ["האי", "תנא", "סבר", "איסור", "חל", "על", "איסור"]) ∧
    (extra food prior true ≠ extra food prior false ↔ food = true ∧ prior = true) := by
  refine ⟨by decide, ?_⟩
  cases food <;> cases prior <;> decide

theorem liquid (seeds : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 105).take 15 = ["לא", "שנו", "אלא", "להכשיר", "את", "הזרעים", "אבל", "לענין", "בישול", "בשר", "בחלב", "מי", "חלב", "אינו", "כחלב"]) ∧
    ((extra seeds false false ≠ extra true false false ↔ seeds = false)) := by
  refine ⟨by decide, ?_⟩
  cases seeds <;> decide

theorem otherSpecies (common distinct : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context114ap9.drop 12).take 5 = ["פרה", "ורחל", "שנאסרו", "עמו", "בהרבעה"] ∧
     (words.drop 129).take 4 = ["בחלב", "פרה", "ורחל", "מנין"]) ∧
    (extend common distinct true = true ↔ common = true ∧ distinct = false) := by
  refine ⟨by decide, ?_⟩
  cases common <;> cases distinct <;> decide

theorem twoSources (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context114ap14.drop 27).take 7 = ["תאמר", "באחותו", "גדולה", "שלא", "נאסרה", "עמו", "בשחיטה"] ∧
     (words.drop 136).take 5 = ["אחותו", "קטנה", "מנין", "אתיא", "מביניא"] ∧
     (words.drop 151).take 3 = ["אחותו", "גדולה", "תוכיח"] ∧
     (words.drop 176).take 3 = ["הצד", "השוה", "שבהן"]) ∧
    ((extend true a b = false ↔ a = true ∧ b = true) ∧ extend true a b = extend true b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem reuse (special : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context114bp1.drop 0).take 4 = ["היא", "עצמה", "בחלבה", "מנין"] ∧
     (words.drop 196).take 5 = ["אחותו", "גדולה", "נמי", "תיתי", "מביניא"] ∧
     (words.drop 204).take 5 = ["אלא", "בחלב", "אמו", "למה", "לי"]) ∧
    (extend true special false = true ∧ extend true false special = true) := by
  refine ⟨by decide, ?_⟩
  cases special <;> decide

end Talmud.ThreeWaysToReadTheDisagreement
