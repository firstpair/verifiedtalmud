import VerifiedTalmud.Catalog
/-! 56a:6–7, 56a:8–9, 56a:12–13, 56a:23. For the alternative to Shmuel’s reading the challenger also supplies a use of the root and an apparent warning. When both candidate warnings are available, only a difference in lexical support could distinguish them by this test. The objections distinguish two names being affected from one acting through the other. Mere presence is too broad exactly when the second name has no such role. Test reading the two verbs as one offense against adding a second act as necessary. The directive names only the one who cursed. Against the background of Yitzḥak Nappaḥa’s reading for the Rabbis, treat ordinary repetition as a second occurrence of the same condition. Contrast adding an independently sufficient class. -/
namespace Talmud.TwoReadingsOfTheSameVerb
open Catalog

def paragraph6 : List String := ["ממאי", "דהאי", "נוקב", "לישנא", "דברוכי", "הוא", "דכתיב", "(במדבר", "כג,", "ח)", "מה", "אקב", "לא", "קבה", "אל", "ואזהרתיה", "מהכא", "(שמות", "כב,", "כז)", "אלהים", "לא", "תקלל"]
def paragraph7 : List String := ["ואימא", "מיברז", "הוא", "דכתיב", "(מלכים", "ב", "יב,", "י)", "ויקב", "חור", "בדלתו", "ואזהרתיה", "מהכא", "(דברים", "יב,", "ג)", "ואבדתם", "את", "שמם", "לא", "תעשון", "כן", "לה'", "אלהיכם"]
def paragraph8 : List String := ["בעינא", "שם", "בשם", "וליכא"]
def paragraph9 : List String := ["ואימא", "דמנח", "שני", "שמות", "אהדדי", "ובזע", "להו", "ההוא", "נוקב", "וחוזר", "ונוקב", "הוא", "ואימא", "דחייק", "שם", "אפומא", "דסכינא", "ובזע", "בה", "ההוא", "חורפא", "דסכינא", "הוא", "דקא", "בזע"]
def paragraph12 : List String := ["ואיבעית", "אימא", "אמר", "קרא", "(ויקרא", "כד,", "יא)", "ויקב", "ויקלל", "למימרא", "דנוקב", "קללה", "הוא"]
def paragraph13 : List String := ["ודילמא", "עד", "דעבד", "תרוייהו", "לא", "סלקא", "דעתך", "דכתיב", "(ויקרא", "כד,", "יד)", "הוצא", "את", "המקלל", "ולא", "כתיב", "הוצא", "את", "הנוקב", "והמקלל", "שמע", "מינה", "חדא", "היא"]
def paragraph23 : List String := ["איש", "איש", "למה", "לי", "דיברה", "תורה", "כלשון", "בני", "אדם"]
def context56ap5 : List String := ["מנהני", "מילי", "אמר", "שמואל", "דאמר", "קרא", "(ויקרא", "כד,", "טז)", "ונוקב", "שם", "וגו'", "בנקבו", "שם", "יומת"]
def context56ap4 : List String := ["גמ׳", "תנא", "עד", "שיברך", "שם", "בשם"]
def context56ap22 : List String := ["ורבי", "יצחק", "נפחא", "אליבא", "דרבנן", "האי", "כגר", "כאזרח", "מאי", "עביד", "ליה", "גר", "ואזרח", "הוא", "דבעינן", "שם", "בשם", "אבל", "עובד", "כוכבים", "לא", "בעינן", "שם", "בשם"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12 ++ paragraph13 ++ paragraph23

def supported (verse warning : Bool) := verse && warning
def bySecond (twoNames secondActs : Bool) := twoNames && secondActs
def required (curses other demandBoth : Bool) := curses && (!demandBoth || other)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context56ap5.drop 2).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((context56ap22.drop 1).take 2 = ["יצחק", "נפחא"]) else
  false

theorem lexicalTest (c p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 3 = ["לישנא", "דברוכי", "הוא"] ∧
     (words.drop 23).take 3 = ["ואימא", "מיברז", "הוא"]) ∧
    (supported c true ≠ supported p true ↔ c ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem instrument (n a : Bool) :
    ((context56ap4.drop 2).take 4 = ["עד", "שיברך", "שם", "בשם"] ∧
     (words.drop 47).take 4 = ["בעינא", "שם", "בשם", "וליכא"] ∧
     (words.drop 59).take 4 = ["נוקב", "וחוזר", "ונוקב", "הוא"] ∧
     (words.drop 71).take 5 = ["חורפא", "דסכינא", "הוא", "דקא", "בזע"]) ∧
    (bySecond n a ≠ n ↔ n = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

theorem oneDescription (c o : Bool) :
    ((words.drop 83).take 6 = ["ויקב", "ויקלל", "למימרא", "דנוקב", "קללה", "הוא"] ∧
     (words.drop 100).take 9 = ["הוצא", "את", "המקלל", "ולא", "כתיב", "הוצא", "את", "הנוקב", "והמקלל"]) ∧
    (required c o false ≠ required c o true ↔ c = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

theorem repetition (a b : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (context56ap22.drop 11).take 6 = ["גר", "ואזרח", "הוא", "דבעינן", "שם", "בשם"] ∧
     (words.drop 113).take 9 = ["איש", "איש", "למה", "לי", "דיברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    ((a || a) ≠ (a || b) ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoReadingsOfTheSameVerb
