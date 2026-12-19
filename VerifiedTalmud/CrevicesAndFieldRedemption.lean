import VerifiedTalmud.Catalog
/-! 25a:9–17. There is no lower limit of a full kor. Follow Mar Ukva bar Ḥama in treating a deep water-filled hollow as unsowable, while a shallow depression belongs to the surrounding field. Count separately assessed sowable land as entering the rate. For a full unit use 48 pundeyon per sela plus one per year left, in a single payment. Record base price, obligation of the additional fifth, and eventual family possession. A priest buying as an outsider shares with the other priests. -/
namespace Talmud.CrevicesAndFieldRedemption
open Catalog

def paragraph9 : List String := ["היו", "שם", "נקעים", "עמוקים", "כו':", "וליקדשו", "באנפי", "נפשייהו"]
def paragraph10 : List String := ["וכי", "תימא", "כיון", "דלא", "הוו", "בית", "כור", "לא", "הוו", "קדשי", "והתניא", "שדה", "מה", "ת\"ל", "לפי", "שנאמר", "(ויקרא", "כז,", "טז)", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף", "אין", "לי", "אלא", "שהקדיש", "כענין", "הזה", "מנין", "לרבות", "לתך", "וחצי", "לתך", "סאה", "ותרקב", "וחצי", "תרקב", "ת\"ל", "שדה", "מ\"מ"]
def paragraph11 : List String := ["אמר", "מר", "עוקבא", "בר", "חמא", "הכא", "בנקעים", "מלאים", "מים", "דלאו", "בני", "זריעה", "נינהו", "דיקא", "נמי", "דקתני", "דומיא", "דסלעים", "ש\"מ"]
def paragraph12 : List String := ["אי", "הכי", "פחות", "מכאן", "נמי", "הנהו", "נגאני", "דארעא", "מיקרו", "שידרי", "דארעא", "מיקרו:"]
def paragraph13 : List String := ["הקדישה", "שתים", "ושלש", "וכו':", "ת\"ר"]
def paragraph14 : List String := ["(ויקרא", "כז,", "יח)", "ונגרע", "מערכך", "אף", "מן", "ההקדש", "שאם", "אכלה", "הקדש", "שנה", "או", "שתים", "אי", "נמי", "לא", "אכלה", "אלא", "שהיתה", "לפניו", "נותן", "סלע", "ופונדיון", "לשנה:"]
def paragraph15 : List String := ["ואם", "אמר", "הריני", "נותן", "כו':", "ת\"ר", "מנין", "שאם", "אמרו", "בעלים", "הרינו", "נותנין", "דבר", "שנה", "בשנה", "שאין", "שומעין", "להם", "ת\"ל", "(ויקרא", "כז,", "יח)", "וחשב", "לו", "הכהן", "את", "הכסף", "עד", "שיהא", "כסף", "כולו", "כאחד", "אחד", "בעלים", "ואחד", "כל", "אדם", "מה", "בין", "בעלים", "לכל", "אדם", "שהבעלים", "נותנין", "חומש", "וכל", "אדם", "אין", "נותנין", "חומש:"]
def paragraph16 : List String := ["מתני׳", "הקדישה", "וגאלה", "אינה", "יוצאה", "מידו", "ביובל", "גאלה", "בנו", "יוצאה", "לאביו", "ביובל", "גאלה", "אחר", "או", "אחד", "מהקרובים", "וגאלה", "מידו", "יוצאה", "לכהנים", "ביובל"]
def paragraph17 : List String := ["גאלה", "אחד", "מן", "הכהנים", "והרי", "היא", "תחת", "ידו", "לא", "יאמר", "הואיל", "והיא", "יוצאה", "לכהנים", "ביובל", "והרי", "היא", "תחת", "ידי", "הרי", "היא", "שלי", "אלא", "יוצאה", "מתחת", "ידו", "ומתחלקת", "לכל", "אחיו", "הכהנים:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context25ap11 : List String := ["אמר", "מר", "עוקבא", "בר", "חמא", "הכא", "בנקעים", "מלאים", "מים", "דלאו", "בני", "זריעה", "נינהו", "דיקא", "נמי", "דקתני", "דומיא", "דסלעים", "ש\"מ"]
def entersRate (deep : Bool) (sowable : Bool) := !deep || sowable
def settle (years : Nat) (owner son : Bool) :=
  (49 * years, owner, owner || son)
def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((context25ap11.drop 1).take 4 = ["מר", "עוקבא", "בר", "חמא"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     (words.drop 5).take 3 = ["וליקדשו", "באנפי", "נפשייהו"] ∧
     (words.drop 41).take 3 = ["לתך", "וחצי", "לתך"] ∧
     (words.drop 57).take 3 = ["בנקעים", "מלאים", "מים"] ∧
     (words.drop 76).take 3 = ["נגאני", "דארעא", "מיקרו"]) ∧
    (entersRate d s = false ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (n : Nat) :
    ((words.drop 82).take 3 = ["הקדישה", "שתים", "ושלש"] ∧
     (words.drop 108).take 4 = ["נותן", "סלע", "ופונדיון", "לשנה:"] ∧
     (words.drop 139).take 5 = ["עד", "שיהא", "כסף", "כולו", "כאחד"] ∧
     (words.drop 169).take 5 = ["גאלה", "בנו", "יוצאה", "לאביו", "ביובל"] ∧
     (words.drop 210).take 4 = ["ומתחלקת", "לכל", "אחיו", "הכהנים:"]) ∧
    (settle (n + 1) true false = (49 * n + 49, true, true) ∧ settle n false true = (49 * n, false, true) ∧ settle n false false = (49 * n, false, false)) := by
  refine ⟨by decide, ?_⟩
  simp [settle, Nat.mul_add]

end Talmud.CrevicesAndFieldRedemption
