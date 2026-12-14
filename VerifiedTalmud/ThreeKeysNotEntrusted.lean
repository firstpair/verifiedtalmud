import VerifiedTalmud.Catalog
/-! 113a:14–16. The keys are of childbirth, rain and the revival of the dead. Rabbi Yosei of Tzippori is taken as Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.ThreeKeysNotEntrusted
open Catalog

def paragraph14 : List String := ["וכתיב", "(מלכים", "א", "יז,", "יז)", "ויהי", "אחר", "הדברים", "האלה", "חלה", "בן", "האשה", "בעלת", "הבית", "בעא", "רחמי", "למיתן", "ליה", "אקלידא", "דתחיית", "המתים", "אמרי", "ליה", "שלש", "מפתחות", "לא", "נמסרו", "לשליח", "של", "חיה", "ושל", "גשמים", "ושל", "תחיית", "המתים", "יאמרו", "שתים", "ביד", "תלמיד", "ואחת", "ביד", "הרב", "אייתי", "הא", "ושקיל", "האי", "דכתיב", "(מלכים", "א", "יח,", "א)", "לך", "הראה", "אל", "אחאב", "[ואתנה]", "מטר"]
def paragraph15 : List String := ["דרש", "ההוא", "גלילאה", "קמיה", "דרב", "חסדא", "משל", "דאליהו", "למה", "הדבר", "דומה", "לגברא", "דטרקיה", "לגליה", "ואבדיה", "למפתחיה"]
def paragraph16 : List String := ["דרש", "ר'", "יוסי", "בצפורי", "אבא", "אליהו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev expoundedAbout (p : Person) : Option Person := if p = «rabbi-yose-b-chalafta» then some «elijah» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 61).take 2 = ["דרב", "חסדא"]) else
  if p = «elijah» then decide ((words.drop 64).take 1 = ["דאליהו"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 75).take 2 = ["יוסי", "בצפורי"]) else
  false

theorem textualCase (keys student : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 5 = ["שלש", "מפתחות", "לא", "נמסרו", "לשליח"] ∧
     (words.drop 36).take 6 = ["שתים", "ביד", "תלמיד", "ואחת", "ביד", "הרב"]) ∧
    (keys = 3 → student = 2 → keys - student = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 75).take 4 = ["יוסי", "בצפורי", "אבא", "אליהו"]) ∧
    (expoundedAbout «rabbi-yose-b-chalafta» = some «elijah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeKeysNotEntrusted
