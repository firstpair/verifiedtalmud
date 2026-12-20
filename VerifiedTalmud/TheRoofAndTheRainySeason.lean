import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88b:13, 88b:16, 88b:19. The preceding mishna discusses the drain and Rabbi Eliezer ben Yaakov. Against the permission to pour on the roof, Ḥananya appeals to its function. Under this premise even a hundred cubits cannot establish absorption. Rava dismisses fear of damage when the courtyard is already affected and fear of suspicion when visible drainage is usual. Removing just one concern leaves the other available. Compare the one and two se’a pits named by Rav Naḥman. Without the summer precaution against pouring two into the smaller pit, only its allowance changes. The reply repeats both grounds. -/
namespace Talmud.TheRoofAndTheRainySeason
open Catalog

def paragraph13 : List String := ["מתני'", "דלא", "כחנניא", "דתניא", "חנניא", "אומר", "אפילו", "גג", "מאה", "אמה", "לא", "ישפוך", "לפי", "שאין", "הגג", "עשוי", "לבלוע", "אלא", "לקלח"]
def paragraph16 : List String := ["א\"ל", "התם", "למאי", "ניחוש", "לה", "אי", "משום", "קלקול", "חצירו", "הא", "מיקלקלא", "וקיימא", "ואי", "משום", "גזירה", "שמא", "יאמרו", "צנורו", "של", "פלוני", "מקלח", "מים", "סתם", "צנורות", "מקלחים", "הם"]
def paragraph19 : List String := ["התם", "מאי", "ניחוש", "לה", "אי", "משום", "קילקול", "הא", "מיקלקלא", "וקיימא", "אי", "משום", "גזירה", "שמא", "יאמרו", "צנורו", "של", "פלוני", "מקלח", "מים", "סתם", "צנורות", "מקלחין", "הן"]
def context88bp10 : List String := ["והא", "מדסיפא", "ר'", "אליעזר", "בן", "יעקב", "רישא", "לאו", "ר\"א", "בן", "יעקב"]
def context88bp14 : List String := ["תנא", "במה", "דברים", "אמורים", "בימות", "החמה", "אבל", "בימות", "הגשמים", "שופך", "ושונה", "ואינו", "נמנע", "מ\"ט", "אמר", "רבא", "אדם", "רוצה", "שיבלעו", "מים", "במקומן"]
def context88bp15 : List String := ["אמר", "ליה", "אביי", "והרי", "שופכין", "דאדם", "רוצה", "שיבלעו", "וקתני", "לא", "ישפוך"]
def context88bp17 : List String := ["אמר", "רב", "נחמן", "בימות", "הגשמים", "עוקה", "מחזיק", "סאתים", "נותנין", "לו", "סאתים", "מחזיק", "סאה", "נותנין", "לו", "סאה", "בימות", "החמה", "מחזיק", "סאתים", "נותנין", "לו", "סאתים", "סאה", "אין", "נותנין", "לו", "כל", "עיקר"]
def context88ap18 : List String := ["ר\"א", "בן", "יעקב", "אומר", "ביב", "שהוא", "קמור", "ארבע", "אמות", "ברה\"ר", "שופכים", "לתוכו", "מים", "בשבת", "וחכ\"א", "אפילו", "גג", "או", "חצר", "מאה", "אמה", "לא", "ישפוך", "על", "פי", "הביב", "אבל", "שופך", "הוא", "לגג", "והמים", "יורדין", "לביב"]
def context88bp18 : List String := ["בימות", "החמה", "נמי", "מחזיק", "סאה", "ניתיב", "ליה", "סאה", "גזרה", "דלמא", "אתי", "ליתן", "ליה", "סאתים", "א\"ה", "בימות", "הגשמים", "נמי", "ליגזור"]
def words : List String := paragraph13 ++ paragraph16 ++ paragraph19

def worries (alreadySpoiled usualFlow : Bool) := !alreadySpoiled || !usualFlow
def allowance (wet : Bool) (capacity : Nat) :=
  if wet || 2 ≤ capacity then capacity else 0
def drains (designedForFlow : Bool) (length : Nat) := designedForFlow || length = 0

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 4).take 2 = ["חנניא", "אומר"]) else
  if p = «eliezer-ben-yaakov-drain» then decide ((context88bp10.drop 3).take 3 = ["אליעזר", "בן", "יעקב"]) else
  if p = «rava» then decide ((context88bp14.drop 14).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((context88bp15.drop 2).take 1 = ["אביי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context88bp17.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem roof (n : Nat) :
    (inPassage «hananyah» = true ∧
     inPassage «eliezer-ben-yaakov-drain» = true ∧
     (context88ap18.drop 26).take 7 = ["אבל", "שופך", "הוא", "לגג", "והמים", "יורדין", "לביב"] ∧
     (words.drop 6).take 6 = ["אפילו", "גג", "מאה", "אמה", "לא", "ישפוך"] ∧
     (words.drop 12).take 7 = ["לפי", "שאין", "הגג", "עשוי", "לבלוע", "אלא", "לקלח"]) ∧
    (drains true 100 ∧ (0 < n → drains true n ∧ ¬drains false n)) := by
  refine ⟨by decide, ?_⟩
  simp [drains] <;> omega

theorem concerns (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 3 = ["הא", "מיקלקלא", "וקיימא"] ∧
     (words.drop 41).take 4 = ["סתם", "צנורות", "מקלחים", "הם"]) ∧
    (worries a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem capacity (c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context88bp18.drop 15).take 4 = ["בימות", "הגשמים", "נמי", "ליגזור"] ∧
     (words.drop 49).take 6 = ["אי", "משום", "קילקול", "הא", "מיקלקלא", "וקיימא"] ∧
     (words.drop 65).take 4 = ["סתם", "צנורות", "מקלחין", "הן"]) ∧
    ((c = 1 ∨ c = 2) → (allowance true c ≠ allowance false c ↔ c = 1)) := by
  refine ⟨by decide, ?_⟩
  intro hc
  rcases hc with rfl | rfl <;> decide

end Talmud.TheRoofAndTheRainySeason
