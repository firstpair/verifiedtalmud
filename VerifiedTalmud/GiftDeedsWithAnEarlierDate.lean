import VerifiedTalmud.Catalog
/-! 19b:6–7, 19b:8, 19b:12–13, 19b:14. On the distinction introduced on 19a, assume a healthy donor made an irrevocable intervening gift. The undelivered earlier deed would create a spurious priority on dates alone. Under first-in-time priority for a healthy donor, any gift already made stays earlier than a new deed dated now. Compare the priority a finder’s older paper could falsely convey. A revocable donor can change the disposition. A son who already gave away the inherited property cannot use his father’s undelivered paper to revoke his own transfer. Test the difference for the same relative dates. For a binding gift by the son, date a fresh instrument at or after that transfer. Neither prior delivery assumption about the old paper can make the new date strictly earlier. -/
namespace Talmud.GiftDeedsWithAnEarlierDate
open Catalog

def paragraph6 : List String := ["כי", "קתני", "בברייתא", "אע\"פ", "ששניהם", "מודים", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה", "בבריא", "דלאו", "בר", "מהדר", "הוא"]
def paragraph7 : List String := ["דאמרינן", "דלמא", "כתבה", "להאי", "מעיקרא", "ואמליך", "ולא", "יהבה", "ליה", "והדר", "כתבה", "לאיניש", "אחרינא", "ויהבה", "ליה", "השתא", "קא", "הדר", "ביה", "מההוא", "דיהבה", "ליה", "וסבר", "מהדר", "לא", "מצינא", "הדרנא", "בי", "אימר", "להו", "דאנא", "להאי", "יהבתא", "וניהדרו", "ניהליה", "כתבא", "כי", "היכי", "דכי", "מפיק", "האי", "כתבא", "דקדים", "זכה", "ביה", "הוא"]
def paragraph8 : List String := ["אלא", "אמרינן", "ליה", "אנן", "האי", "כתבא", "לא", "יהבינן", "ליה", "להאי", "דלמא", "מכתב", "כתבת", "מיהב", "לא", "יהבת", "ניהליה", "ויהבתה", "לאיניש", "אחרינא", "וקא", "הדרת", "ביה", "אי", "לא", "יהבתה", "לאיניש", "אחרינא", "וקא", "בעית", "דתתבה", "להאי", "כתיב", "ליה", "השתא", "כתבא", "אחרינא", "ויהביה", "ניהליה", "דאי", "יהבת", "לאיניש", "אחרינא", "לית", "בה", "פסידא", "דקדים", "זכי"]
def paragraph12 : List String := ["דאמרינן", "דלמא", "כתב", "אבוה", "להאי", "ואמלך", "ולא", "יהביה", "ניהליה", "ובתר", "אבוה", "כתב", "איהו", "לאיניש", "אחרינא", "ויהבה", "ליה", "והשתא", "קא", "הדר", "ביה", "מההוא", "סבר", "מהדר", "לא", "מצינא", "הדרנא", "בי", "אימר", "להו", "דאבא", "יהבה", "ליה", "להאי", "ונתבו", "ליה", "כתביה", "וניזיל", "ונפיק", "מיניה", "דהוא", "זכי", "ונפלוג", "בהדיה"]
def paragraph13 : List String := ["הלכך", "אמרינן", "ליה", "אנן", "האי", "כתבא", "לא", "יהבינן", "ליה", "להאי", "דדלמא", "מכתב", "כתביה", "אבוה", "מיהב", "לא", "יהבה", "ליה", "ויהבתיה", "את", "לאיניש", "אחרינא", "וקא", "הדרת", "ביה"]
def paragraph14 : List String := ["אלא", "אי", "קושטא", "קא", "אמרת", "דיהב", "ליה", "אבוך", "זיל", "את", "השתא", "כתיב", "ליה", "שטרא", "אחרינא", "דאי", "נמי", "לא", "יהבה", "ליה", "אבוה", "וכתבתיה", "את", "לאיניש", "אחרינא", "לית", "בה", "פסידא", "דקמא", "ובתרא", "קמא", "זכי:"]
def context19ap19 : List String := ["אמר", "רבי", "אבא", "בר", "ממל", "לא", "קשיא"]
def context19bp9 : List String := ["מתקיף", "לה", "רב", "זביד", "והא", "אידי", "ואידי", "דייתקאות", "קא", "תני", "אלא", "אמר", "רב", "זביד", "הא", "והא", "בשכיב", "מרע", "ולא", "קשיא", "הא", "ביה", "והא", "בבריה"]
def context19bp1 : List String := ["הא", "בבריא", "והא", "בשכיב", "מרע"]
def context19bp11 : List String := ["כי", "קא", "תני", "בברייתא", "אע\"פ", "ששניהם", "מודים", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה", "בבריה"]
def context19bp10 : List String := ["מתניתין", "דקא", "אמר", "תנו", "נותנין", "בדידיה", "דבר", "מהדר", "הוא", "דאמרינן", "א\"נ", "יהבה", "לאיניש", "אחרינא", "לית", "בה", "פסידא", "דקמא", "ובתרא", "בתרא", "זכי", "דהא", "הדר", "ביה", "מקמא"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13 ++ paragraph14

def apparentPriority (presented intervening : Nat) := presented < intervening
def threatened (revocable deliveredEarlier : Bool) (written other : Nat) :=
  revocable = false ∧ deliveredEarlier = false ∧ apparentPriority written other

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((context19bp9.drop 0).take 4 = ["מתקיף", "לה", "רב", "זביד"]) else
  false

theorem healthy (old intervening : Nat) :
    ((context19bp1.drop 0).take 5 = ["הא", "בבריא", "והא", "בשכיב", "מרע"] ∧
     (context19ap19.drop 0).take 5 = ["אמר", "רבי", "אבא", "בר", "ממל"] ∧
     (words.drop 12).take 5 = ["בבריא", "דלאו", "בר", "מהדר", "הוא"] ∧
     (words.drop 45).take 5 = ["אימר", "להו", "דאנא", "להאי", "יהבתא"] ∧
     (words.drop 58).take 5 = ["כתבא", "דקדים", "זכה", "ביה", "הוא"]) ∧
    (threatened false false old intervening ↔ old < intervening) := by
  refine ⟨by decide, ?_⟩
  simp [threatened, apparentPriority]

theorem replacement (old givenAt now : Nat) :
    ((words.drop 95).take 5 = ["כתיב", "ליה", "השתא", "כתבא", "אחרינא"] ∧
     (words.drop 106).take 5 = ["לית", "בה", "פסידא", "דקדים", "זכי"]) ∧
    (old < givenAt → givenAt < now → apparentPriority old givenAt ∧ ¬ apparentPriority now givenAt) := by
  refine ⟨by decide, ?_⟩
  unfold apparentPriority
  omega

theorem heir (old later : Nat) :
    (inPassage «rav-zevid» = true ∧
     (context19bp11.drop 9).take 5 = ["לא", "לזה", "ולא", "לזה", "בבריה"] ∧
     (context19bp10.drop 21).take 4 = ["דהא", "הדר", "ביה", "מקמא"] ∧
     (words.drop 111).take 9 = ["דאמרינן", "דלמא", "כתב", "אבוה", "להאי", "ואמלך", "ולא", "יהביה", "ניהליה"] ∧
     (words.drop 165).take 8 = ["דדלמא", "מכתב", "כתביה", "אבוה", "מיהב", "לא", "יהבה", "ליה"]) ∧
    (old < later → threatened false false old later ∧ ¬ threatened true false old later) := by
  refine ⟨by decide, ?_⟩
  simp [threatened, apparentPriority]

theorem sonWrites (prior now : Nat) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 188).take 7 = ["זיל", "את", "השתא", "כתיב", "ליה", "שטרא", "אחרינא"] ∧
     (words.drop 208).take 4 = ["דקמא", "ובתרא", "קמא", "זכי:"]) ∧
    (prior ≤ now → ¬ threatened false false now prior ∧ ¬ apparentPriority now prior) := by
  refine ⟨by decide, ?_⟩
  simp [threatened, apparentPriority]

end Talmud.GiftDeedsWithAnEarlierDate
