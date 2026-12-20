import VerifiedTalmud.Catalog
/-! 5b:11–13, 5b:23, 5b:25. The sacrificial act itself accounts for the ordinary prohibition in the pinching comparison. The tereifa already had a prohibition. The additional exclusion stands even if a reply, such as Rav’s omer proposal, is raised. Mar son of Ravina’s Sabbath comparison prompts the question. A commanded circumcision does not prove ordinary use. A rite required on this day gives a distinct feature to test against the tereifa. Treat fringes as a commandment. The next side explains that the priestly garment specifically requires the mixture. The putative counterpart does not require a tereifa. Only matching necessity would restore this comparison. -/
namespace Talmud.WhenTheCommandRequiresTheException
open Catalog

def paragraph11 : List String := ["מה", "למליקה", "שכן", "קדושתה", "אוסרתה", "(בשעת", "קדושתה", "למזבח", "היא", "נאסרה", "להדיוט", "דהיינו", "מליקתה", "אבל", "קודם", "לכן", "לא", "נאסרה", "להדיוט)", "מה", "שאין", "כן", "בטריפה", "שאין", "קדושתה", "אוסרתה"]
def paragraph12 : List String := ["ואם", "השבתה", "כשהוא", "אומר", "מן", "הבקר", "למטה", "שאין", "ת\"ל", "להוציא", "את", "הטריפה"]
def paragraph13 : List String := ["מה", "אם", "השבתה", "(סי'", "רקיח", "מר", "אדא", "לשישי\"ה)"]
def paragraph23 : List String := ["אטו", "מילה", "צורך", "הדיוט", "הוא", "מילה", "מצוה", "היא", "אלא", "מה", "לשבת", "שכן", "מצותה", "בכך"]
def paragraph25 : List String := ["מה", "לכלאים", "שכן", "הותרו", "מכללן", "אצל", "הדיוט", "בציצית", "אטו", "ציצית", "צורך", "הדיוט", "היא", "מצוה", "היא", "אלא"]
def context5bp14 : List String := ["אמר", "רב", "משום", "דאיכא", "למימר", "מנחת", "העומר", "תוכיח", "שאסורה", "להדיוט", "ומותרת", "לגבוה", "מה", "למנחת", "העומר", "שכן", "מתרת", "חדש"]
def context5bp21 : List String := ["מר", "בריה", "דרבינא", "אמר", "משום", "דאיכא", "למימר", "שבת", "תוכיח", "שאסורה", "להדיוט", "ומותרת", "לגבוה"]
def context5bp24 : List String := ["רב", "אדא", "בר", "אבא", "אמר", "משום", "דאיכא", "למימר", "כלאים", "תוכיח", "שאסורין", "להדיוט", "ומותרין", "לגבוה"]
def context5bp10 : List String := ["מליקה", "תוכיח", "שכולה", "איסור", "ואסורה", "להדיוט", "ומותרת", "לגבוה"]
def context5bp22 : List String := ["מה", "לשבת", "שכן", "הותרה", "מכללה", "אצל", "הדיוט", "במילה"]
def context6ap1 : List String := ["מה", "לכלאים", "שמצותו", "בכך"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph23 ++ paragraph25

def priorBan (before sacredAct : Bool) := before || sacredAct
def generalUse (ordinary commanded : Bool) := ordinary && !commanded
def parallel (commandNeedsCase otherNeedsCase : Bool) :=
  commandNeedsCase == otherNeedsCase

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context5bp14.drop 0).take 3 = ["אמר", "רב", "משום"]) else
  if p = «mar-b-ravina» then decide ((context5bp21.drop 0).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «rav-adda-b-abba» then decide ((context5bp24.drop 0).take 4 = ["רב", "אדא", "בר", "אבא"]) else
  false

theorem sourceOfBan (b : Bool) :
    (inPassage «rav» = true ∧
     (context5bp10.drop 0).take 2 = ["מליקה", "תוכיח"] ∧
     (words.drop 0).take 5 = ["מה", "למליקה", "שכן", "קדושתה", "אוסרתה"] ∧
     (words.drop 35).take 3 = ["להוציא", "את", "הטריפה"] ∧
     (words.drop 38).take 3 = ["מה", "אם", "השבתה"]) ∧
    (priorBan b true ≠ priorBan b false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem sabbath (o t : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     (context5bp22.drop 3).take 5 = ["הותרה", "מכללה", "אצל", "הדיוט", "במילה"] ∧
     (words.drop 46).take 8 = ["אטו", "מילה", "צורך", "הדיוט", "הוא", "מילה", "מצוה", "היא"] ∧
     (words.drop 55).take 5 = ["מה", "לשבת", "שכן", "מצותה", "בכך"]) ∧
    (generalUse o true = false ∧ (parallel true t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem mixedFabric (n : Bool) :
    (inPassage «rav-adda-b-abba» = true ∧
     (context6ap1.drop 0).take 4 = ["מה", "לכלאים", "שמצותו", "בכך"] ∧
     (words.drop 60).take 8 = ["מה", "לכלאים", "שכן", "הותרו", "מכללן", "אצל", "הדיוט", "בציצית"] ∧
     (words.drop 68).take 8 = ["אטו", "ציצית", "צורך", "הדיוט", "היא", "מצוה", "היא", "אלא"]) ∧
    (generalUse true true = false ∧ (parallel n false = false ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhenTheCommandRequiresTheException
