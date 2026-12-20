import VerifiedTalmud.Catalog
/-! 95a:19–20, 95a:21, 95a:22, 95a:23–24. In the dispute of Rav Aḥa and Ravina leave the sides unattributed. Number the borrower zero, paid custodian one and unpaid custodian two. Deriving negligence liability from the last does not automatically extend the exemption to it. Assume negligence is chargeable by inference for the borrower and paid custodian. With relief confined to explicit liabilities, participation alone has no effect on that inferred liability. Extend the exemption to the unpaid custodian’s own negligence rule and carry that qualification through the inference. The outcome changes precisely in the owner’s presence. The paid custodian is also omitted. On the answer continuing onto the next side the list is restricted to explicit cases, so exemption and nonexemption by inference can both yield silence. -/
namespace Talmud.HowFarTheOwnerExemptionExtends
open Catalog

def paragraph19 : List String := ["מ\"ד", "חייב", "קסבר", "מקרא", "נדרש", "לפניו", "ולא", "לפני", "פניו"]
def paragraph20 : List String := ["הלכך", "אם", "בעליו", "עמו", "אשומר", "חנם", "לא", "כתיב", "ופשיעה", "נמי", "בשומר", "שכר", "ובשואל", "לא", "כתיב", "הלכך", "בשומר", "שכר", "ובשואל", "לחיוב", "אתיא", "בקל", "וחומר", "משומר", "חנם"]
def paragraph21 : List String := ["אבל", "בבעלים", "לפטור", "אף", "בשומר", "שכר", "ובשואל", "לא", "מ\"ט", "כי", "כתיב", "אם", "בעליו", "עמו", "לא", "ישלם", "אשואל", "ואשומר", "שכר", "אהנך", "חיובי", "דכתיב", "בהו", "בהדיא", "הוא", "דמיכתב"]
def paragraph22 : List String := ["מ\"ד", "פטור", "קסבר", "מקרא", "נדרש", "לפניו", "ולפני", "פניו", "וכי", "כתיב", "אם", "בעליו", "עמו", "אשומר", "חנם", "נמי", "כתיב"]
def paragraph23 : List String := ["תנן", "השואל", "הפרה", "ושאל", "בעליה", "עמה", "השואל", "הפרה", "ושכר", "בעליה", "עמה", "שאל", "בעליה", "או", "שכרן", "ואחר", "כך", "שאל", "הפרה", "ומתה", "פטור", "ואילו", "ש\"ח", "לא", "קתני"]
def paragraph24 : List String := ["ולטעמיך", "ש\"ש", "מי", "קתני"]
def context95ap18 : List String := ["איתמר", "פשיעה", "בבעלים", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "חייב", "וחד", "אמר", "פטור"]
def context95ap25 : List String := ["אלא", "תנא", "מילתא"]
def context95bp1 : List String := ["דכתיבא", "בהדיא", "קתני", "דאתיא", "מדרשא", "לא", "קתני"]
def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24

def reaches (both : Bool) (distance : Nat) := decide (distance ≤ if both then 2 else 1)
def negligentDue (both owner : Bool) := !(reaches both 2 && owner)
def listed (explicitRule _applies : Bool) := explicitRule

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context95ap18.drop 5).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context95ap18.drop 7).take 1 = ["ורבינא"]) else
  false

theorem distance (d : Nat) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 6 = ["מקרא", "נדרש", "לפניו", "ולא", "לפני", "פניו"] ∧
     (words.drop 28).take 6 = ["לחיוב", "אתיא", "בקל", "וחומר", "משומר", "חנם"]) ∧
    (reaches false d ≠ reaches true d ↔ d = 2) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]
  omega

theorem explicitOnly (owner : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 53).take 7 = ["אהנך", "חיובי", "דכתיב", "בהו", "בהדיא", "הוא", "דמיכתב"]) ∧
    (negligentDue false owner = true ∧ reaches false 1 = true) := by
  refine ⟨by decide, ?_⟩
  cases owner <;> decide

theorem longer (owner : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 63).take 5 = ["מקרא", "נדרש", "לפניו", "ולפני", "פניו"] ∧
     (words.drop 73).take 4 = ["אשומר", "חנם", "נמי", "כתיב"]) ∧
    (negligentDue false owner ≠ negligentDue true owner ↔ owner = true) := by
  refine ⟨by decide, ?_⟩
  cases owner <;> decide

theorem omitted (applies : Bool) :
    ((context95ap25.drop 0).take 3 = ["אלא", "תנא", "מילתא"] ∧
     (context95bp1.drop 0).take 7 = ["דכתיבא", "בהדיא", "קתני", "דאתיא", "מדרשא", "לא", "קתני"] ∧
     (words.drop 98).take 4 = ["ואילו", "ש\"ח", "לא", "קתני"] ∧
     (words.drop 103).take 3 = ["ש\"ש", "מי", "קתני"]) ∧
    (listed false applies = listed false (!applies) ∧ listed true applies ≠ listed false applies) := by
  refine ⟨by decide, ?_⟩
  cases applies <;> decide

end Talmud.HowFarTheOwnerExemptionExtends
