import VerifiedTalmud.Catalog
/-! 44a:3–7. The story first spells out four and later uses a numeral. Take the reported sum as four hundred gold coins. Natan introduces the illustration. The speaker compares the four fringes to four witnesses and separately reads a repeated divine declaration as punishment and reward. -/
namespace Talmud.NatansIllustrationFromTheFourFringes
open Catalog

def paragraph3 : List String := ["תניא", "א\"ר", "נתן", "אין", "לך", "כל", "מצוה", "קלה", "שכתובה", "בתורה", "שאין", "מתן", "שכרה", "בעה\"ז", "ולעה\"ב", "איני", "יודע", "כמה", "צא", "ולמד", "ממצות", "ציצית"]
def paragraph4 : List String := ["מעשה", "באדם", "אחד", "שהיה", "זהיר", "במצות", "ציצית", "שמע", "שיש", "זונה", "בכרכי", "הים", "שנוטלת", "ד'", "מאות", "זהובים", "בשכרה", "שיגר", "לה", "ארבע", "מאות", "זהובים", "וקבע", "לה", "זמן", "כשהגיע", "זמנו", "בא", "וישב", "על", "הפתח"]
def paragraph5 : List String := ["נכנסה", "שפחתה", "ואמרה", "לה", "אותו", "אדם", "ששיגר", "ליך", "ד'", "מאות", "זהובים", "בא", "וישב", "על", "הפתח", "אמרה", "היא", "יכנס", "נכנס", "הציעה", "לו", "ז'", "מטות", "שש", "של", "כסף", "ואחת", "של", "זהב", "ובין", "כל", "אחת", "ואחת", "סולם", "של", "כסף", "ועליונה", "של", "זהב"]
def paragraph6 : List String := ["עלתה", "וישבה", "על", "גבי", "עליונה", "כשהיא", "ערומה", "ואף", "הוא", "עלה", "לישב", "ערום", "כנגדה", "באו", "ד'", "ציציותיו", "וטפחו", "לו", "על", "פניו", "נשמט", "וישב", "לו", "ע\"ג", "קרקע", "ואף", "היא", "נשמטה", "וישבה", "ע\"ג", "קרקע", "אמרה", "לו", "גפה", "של", "רומי", "שאיני", "מניחתך", "עד", "שתאמר", "לי", "מה", "מום", "ראית", "בי"]
def paragraph7 : List String := ["אמר", "לה", "העבודה", "שלא", "ראיתי", "אשה", "יפה", "כמותך", "אלא", "מצוה", "אחת", "ציונו", "ה'", "אלהינו", "וציצית", "שמה", "וכתיב", "בה", "(במדבר", "טו,", "מא)", "אני", "ה'", "אלהיכם", "שתי", "פעמים", "אני", "הוא", "שעתיד", "ליפרע", "ואני", "הוא", "שעתיד", "לשלם", "שכר", "עכשיו", "נדמו", "עלי", "כד'", "עדים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev teacher := «rabbi-natan-habavli»
abbrev payment (hundreds : Nat) := 100 * hundreds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 2).take 1 = ["נתן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 22).take 3 = ["מעשה", "באדם", "אחד"] ∧
     (words.drop 39).take 5 = ["שיגר", "לה", "ארבע", "מאות", "זהובים"] ∧
     (words.drop 57).take 7 = ["אותו", "אדם", "ששיגר", "ליך", "ד'", "מאות", "זהובים"]) ∧
    (payment n = 400 ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold payment
  omega

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 3 = ["תניא", "א\"ר", "נתן"] ∧
     (words.drop 105).take 3 = ["באו", "ד'", "ציציותיו"] ∧
     (words.drop 161).take 2 = ["שתי", "פעמים"] ∧
     (words.drop 172).take 5 = ["עכשיו", "נדמו", "עלי", "כד'", "עדים"]) ∧
    (teacher = «rabbi-natan-habavli» ∧ paragraph6.count "ד'" = 1 ∧ paragraph6[14]? = paragraph5[8]? ∧ paragraph7[24]? = some "שתי" ∧ paragraph7.count "שעתיד" = 2 ∧ paragraph7[38]? = some "כד'" ∧ paragraph7.getLast? = some "עדים") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NatansIllustrationFromTheFourFringes
