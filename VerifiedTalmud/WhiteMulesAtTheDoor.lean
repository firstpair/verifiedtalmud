import VerifiedTalmud.Catalog
/-! 7b:7–10. The first flag marks white mules, which he likens to the Angel of Death, the second the invitation; with the mules present he will not eat there, however he is invited. Rabbi is Rabbi Yehuda HaNasi. Yes: as the dead man revived on touching Elisha’s bones; the model gives a righteous person after death more than in life, from any base. -/
namespace Talmud.WhiteMulesAtTheDoor
open Catalog

def paragraph7 : List String := ["כי", "אתא", "איתרמי", "על", "בההוא", "פיתחא", "דהוו", "קיימין", "ביה", "כודנייתא", "חוורתא", "אמר", "מלאך", "המות", "בביתו", "של", "זה", "ואני", "אסעוד", "אצלו"]
def paragraph8 : List String := ["שמע", "רבי", "נפק", "לאפיה", "אמר", "ליה", "מזבנינא", "להו", "אמר", "ליה", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול"]
def paragraph9 : List String := ["מפקרנא", "להו", "מפשת", "היזקא", "עקרנא", "להו", "איכא", "צער", "בעלי", "חיים", "קטילנא", "להו", "איכא", "(דברים", "כ,", "יט)", "בל", "תשחית"]
def paragraph10 : List String := ["הוה", "קא", "מבתש", "ביה", "טובא", "גבה", "טורא", "בינייהו", "בכה", "רבי", "ואמר", "מה", "בחייהן", "כך", "במיתתן", "על", "אחת", "כמה", "וכמה", "דאמר", "ר'", "חמא", "בר", "חנינא", "גדולים", "צדיקים", "במיתתן", "יותר", "מבחייהן", "שנאמר", "(מלכים", "ב", "יג,", "כא)", "ויהי", "הם", "קוברים", "איש", "והנה", "ראו", "[את]", "הגדוד", "וישליכו", "את", "האיש", "בקבר", "אלישע", "וילך", "ויגע", "האיש", "בעצמות", "אלישע", "ויחי", "ויקם", "על", "רגליו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev eatsThere (whiteMules invited : Bool) := invited && !whiteMules
abbrev greatness (alive : Bool) (base : Nat) : Nat := if alive then base else base + 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 20).take 2 = ["שמע", "רבי"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 76).take 4 = ["ר'", "חמא", "בר", "חנינא"]) else
  if p = «elisha» then decide ((words.drop 106).take 2 = ["בעצמות", "אלישע"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 12).take 8 = ["מלאך", "המות", "בביתו", "של", "זה", "ואני", "אסעוד", "אצלו"]) ∧
    (eatsThere true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (b : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 80).take 5 = ["גדולים", "צדיקים", "במיתתן", "יותר", "מבחייהן"]) ∧
    (greatness true b < greatness false b) := by
  refine ⟨by decide, ?_⟩
  simp [greatness]

end Talmud.WhiteMulesAtTheDoor
