import VerifiedTalmud.Catalog
/-! 9b:10, 9b:11, 9b:12. In the discussion following Rabbi Ḥiyya bar Abba’s report from Rabbi Yoḥanan, hold the temporal condition separate from the inclusive expression. Compare a general extension with the actual dependency on observance in the land. Count credited years at the Tishrei boundary without deciding how a partial first year qualifies. The transition from within the first three to the fourth is unique. For the planting verse the year is unaccompanied by months. The Tishrei text has that form and the Nisan text explicitly mentions months. Vary the target to show the force of the criterion. -/
namespace Talmud.ReleaseAcrossBordersAndYearsOfPlanting
open Catalog

def paragraph10 : List String := ["והכתיב", "יובל", "ההוא", "דאפילו", "בחוצה", "לארץ", "והכתיב", "בארץ", "ההוא", "בזמן", "שנוהג", "דרור", "בארץ", "נוהג", "בחוצה", "לארץ", "בזמן", "שאינו", "נוהג", "בארץ", "אינו", "נוהג", "בחוצה", "לארץ"]
def paragraph11 : List String := ["ולנטיעה:", "מנלן", "דכתיב", "(ויקרא", "יט,", "כג)", "שלש", "שנים", "ערלים", "וכתיב", "(ויקרא", "יט,", "כד)", "ובשנה", "הרביעית", "ויליף", "שנה", "שנה", "מתשרי", "דכתיב", "(דברים", "יא,", "יב)", "מראשית", "השנה"]
def paragraph12 : List String := ["וליגמר", "שנה", "שנה", "מניסן", "דכתיב", "(שמות", "יב,", "ב)", "ראשון", "הוא", "לכם", "לחדשי", "השנה", "דנין", "שנה", "שאין", "עמה", "חדשים", "משנה", "שאין", "עמה", "חדשים", "ואין", "דנין", "שנה", "שאין", "עמה", "חדשים", "משנה", "שיש", "עמה", "חדשים:"]
def context9bp9 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "זו", "דברי", "ר'", "יהודה", "ור'", "יוסי", "אבל", "חכמים", "אומרים", "שלשתן", "מעכבות", "בו", "קסברי", "מקרא", "נדרש", "לפניו", "ולפני", "פניו", "ולאחריו"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def outside (included active : Bool) := included && active
def analogous (plantWithMonths candidateWithMonths : Bool) :=
  plantWithMonths == candidateWithMonths

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((context9bp9.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context9bp9.drop 6).take 3 = ["יוחנן", "זו", "דברי"]) else
  false

theorem localCondition (i a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["בזמן", "שנוהג", "דרור", "בארץ", "נוהג", "בחוצה", "לארץ"]) ∧
    (outside i a ≠ i ↔ i = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

theorem fourthYear (n : Nat) :
    ((words.drop 30).take 3 = ["שלש", "שנים", "ערלים"] ∧
     (words.drop 37).take 2 = ["ובשנה", "הרביעית"] ∧
     (words.drop 39).take 4 = ["ויליף", "שנה", "שנה", "מתשרי"]) ∧
    ((n ≤ 3 ∧ 3 < n+1) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem preferredAnalogy (m : Bool) :
    ((words.drop 71).take 10 = ["ואין", "דנין", "שנה", "שאין", "עמה", "חדשים", "משנה", "שיש", "עמה", "חדשים:"]) ∧
    (analogous m false ≠ analogous m true ∧ (analogous m false = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ReleaseAcrossBordersAndYearsOfPlanting
