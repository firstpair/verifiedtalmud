import VerifiedTalmud.Catalog
/-! 3b:3–4, 3b:5–6, 3b:7–8, 3b:9, 3b:13. Distinguish the usual wording for a voluntary nest from birds. A passing nazirite supplies context, and purity removes the particular alternative of paying for that individual’s impurity offerings. These facts model grounds for concern. Fix the explicit allusion. Reish Lakish allows association through adjacency, while Rabbi Yoḥanan still looks for a passing nazirite in the proposed case. The objection cites Daniel. The reply uses Isaiah as a direct basis. Where the latter suffices, enabling adjacency cannot change the result. Count distinct restrictions mentioned out of the total set. Compare one or more with the requirement to specify the whole set. The mishna assigns the full status upon qualification. Keep that as the proposal challenged on 4a. In the alternative example compare an existing oath to drink with the later prohibition of a nazirite. Test only the collision of the two undertakings. -/
namespace Talmud.BirdsAnOathAndPartialNaziriteship
open Catalog

def paragraph3 : List String := ["מכדי", "חיישינן", "קאמר", "דלמא", "צפורי", "נדבה", "קיבל", "עליו", "א\"כ", "הרי", "עלי", "קן", "מבעי", "ליה"]
def paragraph4 : List String := ["ודלמא", "הרי", "עלי", "צפורי", "מצורע", "קאמר", "כגון", "שהיה", "נזיר", "עובר", "לפניו", "ודלמא", "נזיר", "טמא", "ולפוטרו", "מן", "קרבנותיו", "קאמר", "כגון", "שהיה", "נזיר", "טהור", "עובר", "לפניו"]
def paragraph5 : List String := ["מאי", "בינייהו"]
def paragraph6 : List String := ["איכא", "בינייהו", "כגון", "דאמר", "ציפרין", "הסמוכין", "לשער", "עלי", "לר'", "יוחנן", "אע\"ג", "דאמר", "הכי", "אי", "נזיר", "עובר", "לפניו", "אין", "אי", "לא", "לא", "לרשב\"ל", "אע\"ג", "דאין", "נזיר", "עובר", "לפניו"]
def paragraph7 : List String := ["מי", "איכא", "למ\"ד", "לא", "מתפיס", "איניש", "במילתא", "דסמיך", "ליה", "והתניא", "האומר", "ימין", "הרי", "זו", "שבועה", "מ\"ט", "לאו", "משום", "דכתי'", "(דניאל", "יב,", "ז)", "וירם", "ימינו", "ושמאלו", "אל", "השמים", "וישבע", "בחי", "העולם"]
def paragraph8 : List String := ["אמרי", "לא", "משום", "דימין", "גופיה", "איקרי", "שבועה", "דתניא", "מניין", "לאומר", "ימין", "שהיא", "שבועה", "שנאמר", "(ישעיהו", "סב,", "ח)", "נשבע", "ה'", "בימינו", "ומניין", "לאומר", "שמאל", "שהיא", "שבועה", "שנאמר", "(ישעיהו", "סב,", "ח)", "ובזרוע", "עוזו:"]
def paragraph9 : List String := ["מתני׳", "הריני", "נזיר", "מן", "החרצנים", "ומן", "הזגים", "ומן", "התגלחת", "ומן", "הטומאה", "הרי", "זה", "נזיר", "וכל", "דקדוקי", "נזירות", "עליו:"]
def paragraph13 : List String := ["מאי", "היא", "קדושתא", "ואבדלתא"]
def context3bp2 : List String := ["ר'", "יוחנן", "אמר", "דכ\"ע", "לא", "מתפיס", "אלא", "היינו", "טעמא", "דר\"מ", "דחיישינן", "שמא", "צפורי", "נזיר", "טמא", "קיבל", "עליו"]
def context3ap11 : List String := ["הרי", "עלי", "ציפרין", "רבי", "מאיר", "אומר", "נזיר:", "מאי", "טעמא", "דרבי", "מאיר", "אמר", "ריש", "לקיש", "ציפרין", "סמוכין", "לשיער", "קיבל", "עליו", "דכתיב", "(דניאל", "ד,", "ל)", "עד", "די", "שעריה", "כנשרין", "רבה", "וטפרוהי", "כצפרין"]
def context3bp10 : List String := ["גמ׳", "מתני'", "דלא", "כר'", "שמעון", "דתניא", "ר\"ש", "אומר", "אינו", "חייב", "עד", "שידור", "מכולם", "ורבנן", "אמרי", "אפילו", "לא", "נזר", "אלא", "בחד", "מנהון", "הוי", "נזיר"]
def context3bp12 : List String := ["ור'", "שמעון", "נמי", "הכתיב", "מיין", "ושכר", "יזיר", "ההוא", "מיבעי", "ליה", "לאסור", "יין", "מצוה", "כיין", "הרשות"]
def context4ap1 : List String := ["הרי", "מושבע", "ועומד", "עליו", "מהר", "סיני"]
def context4ap2 : List String := ["אלא", "כי", "הא", "דאמר", "רבא", "שבועה", "שאשתה", "וחזר", "ואמר", "הריני", "נזיר", "אתיא", "נזירות", "חיילא", "על", "שבועה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph13

def possibleVow (ordinaryNest passing pure : Bool) := !ordinaryNest && passing && pure
def birdReading (allowsAssociation passing : Bool) := allowsAssociation || passing
def directOath (express association : Bool) := express || association

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context3bp2.drop 1).take 2 = ["יוחנן", "אמר"]) else
  if p = «rabbi-meir» then decide ((context3bp2.drop 9).take 1 = ["דר\"מ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context3ap11.drop 11).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((context3bp10.drop 4).take 2 = ["שמעון", "דתניא"]) else
  false

theorem alternatives (n p t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["הרי", "עלי", "קן", "מבעי", "ליה"] ∧
     (words.drop 32).take 6 = ["כגון", "שהיה", "נזיר", "טהור", "עובר", "לפניו"]) ∧
    (possibleVow n p t = true ↔ n = false ∧ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> cases t <;> decide

theorem hair (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 2 = ["מאי", "בינייהו"] ∧
     (words.drop 44).take 4 = ["ציפרין", "הסמוכין", "לשער", "עלי"]) ∧
    (birdReading true p ≠ birdReading false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem rightHand (e : Bool) :
    ((words.drop 77).take 5 = ["האומר", "ימין", "הרי", "זו", "שבועה"] ∧
     (words.drop 99).take 5 = ["משום", "דימין", "גופיה", "איקרי", "שבועה"]) ∧
    (directOath e true = directOath e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem allDetails (k total : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context3bp10.drop 13).take 10 = ["ורבנן", "אמרי", "אפילו", "לא", "נזר", "אלא", "בחד", "מנהון", "הוי", "נזיר"] ∧
     (words.drop 139).take 7 = ["הרי", "זה", "נזיר", "וכל", "דקדוקי", "נזירות", "עליו:"]) ∧
    (k ≤ total → ((1 ≤ k ∧ k ≠ total) ↔ 0 < k ∧ k < total)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem wine (drink vow : Bool) :
    ((context3bp12.drop 10).take 5 = ["לאסור", "יין", "מצוה", "כיין", "הרשות"] ∧
     (context4ap1.drop 0).take 6 = ["הרי", "מושבע", "ועומד", "עליו", "מהר", "סיני"] ∧
     (context4ap2.drop 5).take 6 = ["שבועה", "שאשתה", "וחזר", "ואמר", "הריני", "נזיר"] ∧
     (words.drop 146).take 4 = ["מאי", "היא", "קדושתא", "ואבדלתא"]) ∧
    ((drink && !vow) ≠ drink ↔ drink = true ∧ vow = true) := by
  refine ⟨by decide, ?_⟩
  cases drink <;> cases vow <;> decide

end Talmud.BirdsAnOathAndPartialNaziriteship
