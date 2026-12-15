import VerifiedTalmud.Catalog
/-! 31b:1–4. Count the two priests in the first paragraph and four in the second. The last three bring flour, griddle cakes and wine. Extract the paired foreleg and hind leg after the Gemara’s introductory formula. -/
namespace Talmud.NineAssignmentsAtTheRamp
open Catalog

def paragraph1 : List String := ["הראשון", "בראש", "וברגל", "הראש", "בימינו", "וחוטמו", "כלפי", "זרועו", "קרניו", "בין", "אצבעותיו", "בית", "שחיטתו", "מלמעלן", "והפדר", "נתון", "עליה", "הרגל", "של", "ימין", "בשמאלו", "ובית", "עורן", "לחוץ", "השני", "בשתי", "ידים", "של", "ימין", "בימינו", "ושל", "שמאל", "בשמאלו", "ובית", "עורן", "לחוץ"]
def paragraph2 : List String := ["השלישי", "בעוקץ", "וברגל", "העוקץ", "בימינו", "והאליה", "מדולדלת", "בין", "אצבעותיו", "ואצבע", "הכבד", "ושתי", "כליות", "עמו", "הרגל", "של", "שמאל", "בשמאלו", "ובית", "עורן", "לחוץ", "הרביעי", "בחזה", "ובגרה", "החזה", "בימינו", "והגרה", "בשמאלו", "וצלעותיו", "בין", "שני", "אצבעותיו", "החמישי", "בשתי", "דפנות", "של", "ימין", "בימינו", "ושל", "שמאל", "בשמאלו", "ובית", "עורן", "לחוץ", "הששי", "קרבים", "הנתונים", "בבזך", "וכרעים", "על", "גביהן", "מלמעלה"]
def paragraph3 : List String := ["הז'", "בסולת", "השמיני", "בחביתים", "התשיעי", "ביין", "הלכו", "ונתנום", "מחצי", "כבש", "ולמטה", "במערבו", "ומלחום", "וירדו", "ובאו", "להן", "ללשכת", "הגזית", "לקרות", "את", "שמע:"]
def paragraph4 : List String := ["גמ׳", "תנא", "יד", "ורגל", "כעקידת", "יצחק", "בן", "אברהם:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev groups : List Nat := [2,4,3]
abbrev lastThree := paragraph3.take 6
abbrev pairOfLimbs := (paragraph4.drop 2).take 2

def inPassage (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 114).take 1 = ["יצחק"]) else
  if p = «abraham» then decide ((words.drop 115).take 2 = ["בן", "אברהם:"]) else
  false

theorem textualCase  :
    (inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 0).take 3 = ["הראשון", "בראש", "וברגל"] ∧
     (words.drop 24).take 3 = ["השני", "בשתי", "ידים"] ∧
     (words.drop 36).take 3 = ["השלישי", "בעוקץ", "וברגל"] ∧
     (words.drop 80).take 4 = ["הששי", "קרבים", "הנתונים", "בבזך"] ∧
     (words.drop 88).take 6 = ["הז'", "בסולת", "השמיני", "בחביתים", "התשיעי", "ביין"]) ∧
    (groups.sum = 9 ∧ lastThree.length = 2 * groups.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 111).take 6 = ["יד", "ורגל", "כעקידת", "יצחק", "בן", "אברהם:"]) ∧
    (pairOfLimbs = ["יד","ורגל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineAssignmentsAtTheRamp
