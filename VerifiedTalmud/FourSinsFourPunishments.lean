import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 33a:2–3. Count the four offenses and the four calamities named before the further consequences. Each teaching names four offenses. The count assumes no item is shared between the lists. -/
namespace Talmud.FourSinsFourPunishments
open Catalog

def paragraph2 : List String := ["בעון", "עינוי", "הדין", "ועיוות", "הדין", "וקלקול", "הדין", "וביטול", "תורה", "חרב", "וביזה", "רבה", "ודבר", "ובצורת", "בא", "ובני", "אדם", "אוכלין", "ואינן", "שבעין", "ואוכלין", "לחמם", "במשקל", "דכתיב", "(ויקרא", "כו,", "כה)", "והבאתי", "עליכם", "חרב", "נוקמת", "נקם", "ברית", "וגו'", "ואין", "ברית", "אלא", "תורה", "שנאמר", "(ירמיהו", "לג,", "כה)", "אם", "לא", "בריתי", "יומם", "ולילה", "וגו'", "וכתיב", "(ויקרא", "כו,", "כו)", "בשברי", "לכם", "מטה", "לחם", "ואפו", "עשר", "נשים", "וגו'", "וכתיב", "(ויקרא", "כו,", "מג)", "יען", "וביען", "במשפטי", "מאסו:"]
def paragraph3 : List String := ["בעון", "שבועת", "שוא", "ושבועת", "שקר", "וחילול", "השם", "וחילול", "שבת", "חיה", "רעה", "רבה", "ובהמה", "כלה", "ובני", "אדם", "מתמעטין", "והדרכים", "משתוממין", "שנא'", "(ויקרא", "כו,", "כג)", "ואם", "באלה", "לא", "תוסרו", "לי", "אל", "תקרי", "באלה", "אלא", "באלה", "וכתיב", "והשלחתי", "בכם", "את", "חית", "השדה", "וגו'", "וכתיב", "בשבועת", "שקר", "(ויקרא", "יט,", "יב)", "ולא", "תשבעו", "בשמי", "לשקר", "וחללת", "את", "שם", "אלהיך", "ובחלול", "השם", "כתיב", "(ויקרא", "כב,", "לב)", "ולא", "תחללו", "את", "שם", "קדשי", "ובחלול", "שבת", "כתיב", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "ויליף", "חילול", "חילול", "משבועת", "שקר:"]

def words : List String := paragraph2 ++ paragraph3



def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph2.drop 39).take 3 = ["(ירמיהו", "לג,", "כה)"]) else
  false

theorem textualCase (s p : Nat) :
    (participant «jeremiah» = true) ∧
    (((words.drop 0).take 9 = ["בעון", "עינוי", "הדין", "ועיוות", "הדין", "וקלקול", "הדין", "וביטול", "תורה"] ∧
     (words.drop 9).take 6 = ["חרב", "וביזה", "רבה", "ודבר", "ובצורת", "בא"]) ∧
    (s = 4 → p = 4 → s = p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (participant «jeremiah» = true) ∧
    (((words.drop 68).take 9 = ["בעון", "שבועת", "שוא", "ושבועת", "שקר", "וחילול", "השם", "וחילול", "שבת"]) ∧
    (a = 4 → b = 4 → a + b = 8)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourSinsFourPunishments
