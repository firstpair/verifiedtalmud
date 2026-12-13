import VerifiedTalmud.Catalog
/-! 26b:12–14. Compare the logical grounds raised for ordinary documents. Passing the remaining test is not a general ruling of validity. When the debt has been paid both tests fail regardless of appearances. Quantify over both possible appearance flags. -/
namespace Talmud.PappiDocumentObjections
open Catalog

def paragraph12 : List String := ["ואפי'", "בשאר", "שטרות", "נמי", "והאמר", "רב", "פפי", "משמיה", "דרבא", "האי", "אשרתא", "דדייני", "דמיכתבה", "מקמי", "דליסהדי", "סהדי", "אחתימת", "ידייהו", "פסולה", "אלמא", "מיחזי", "כשיקרא", "ה\"נ", "מיחזי", "כשיקרא"]
def paragraph13 : List String := ["וליתא", "מדרב", "נחמן", "דאמר", "רב", "נחמן", "אומר", "היה", "ר\"מ", "אפילו", "מצאו", "באשפה", "חתמו", "ונתנו", "לה", "כשר", "ואפילו", "רבנן", "לא", "פליגי", "עליה", "דר\"מ", "אלא", "בגיטי", "נשים", "דבעינן", "כתיבה", "לשמה", "אבל", "בשאר", "שטרות", "לא"]
def paragraph14 : List String := ["דא\"ר", "אסי", "א\"ר", "יוחנן", "שטר", "שלוה", "בו", "ופרעו", "אינו", "חוזר", "ולוה", "בו", "שכבר", "נמחל", "שעבודו", "טעמא", "דנמחל", "שעבודו", "אבל", "משום", "שיקרא", "לא", "חיישינן:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev firstTest (appearsFalse discharged : Bool) := appearsFalse = false ∧ discharged = false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 6).take 1 = ["פפי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 60).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 2 = ["מיחזי", "כשיקרא"] ∧
     (words.drop 69).take 3 = ["שכבר", "נמחל", "שעבודו"] ∧
     (words.drop 75).take 5 = ["אבל", "משום", "שיקרא", "לא", "חיישינן:"]) ∧
    ((d = false ∧ ¬ firstTest a d) ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 61).take 4 = ["שטר", "שלוה", "בו", "ופרעו"] ∧
     (words.drop 65).take 4 = ["אינו", "חוזר", "ולוה", "בו"] ∧
     (words.drop 72).take 3 = ["טעמא", "דנמחל", "שעבודו"]) ∧
    ((∀ a : Bool, firstTest a d ↔ d = false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PappiDocumentObjections
