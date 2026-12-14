import VerifiedTalmud.Catalog
/-! 62a:6–9. The flags record that he used his standing as a scholar and that he could have appeased the man with money, being very wealthy. The flags record use of the holy vessels that had become profane and use of the crown of Torah. The argument is Rabbi Eliezer bar Rabbi Tzadok’s; he is not linked because two sages bear that name. -/
namespace Talmud.CrownNotToBeUsed
open Catalog

def paragraph6 : List String := ["ורבי", "טרפון", "כיון", "דכי", "אכיל", "דהוקפלו", "רוב", "המקצועות", "הוה", "אמאי", "צעריה", "ההוא", "גברא", "משום", "דההוא", "הוו", "גנבי", "ליה", "ענבי", "כולה", "שתא", "וכיון", "דאשכחיה", "לר'", "טרפון", "סבר", "היינו", "דגנבן", "אי", "הכי", "אמאי", "ציער", "נפשיה", "משום", "דרבי", "טרפון", "עשיר", "גדול", "הוה", "והוה", "ליה", "לפייסו", "בדמים"]
def paragraph7 : List String := ["תניא", "(דברים", "ל,", "כ)", "לאהבה", "את", "ה'", "אלהיך", "לשמוע", "בקולו", "ולדבקה", "בו", "שלא", "יאמר", "אדם", "אקרא", "שיקראוני", "חכם", "אשנה", "שיקראוני", "רבי", "אשנן", "שאהיה", "זקן", "ואשב", "בישיבה"]
def paragraph8 : List String := ["אלא", "למד", "מאהבה", "וסוף", "הכבוד", "לבא", "שנאמר", "(משלי", "ז,", "ג)", "קשרם", "על", "אצבעותיך", "כתבם", "על", "לוח", "לבך", "ואומר", "(משלי", "ג,", "יז)", "דרכיה", "דרכי", "נועם", "ואומר", "(משלי", "ג,", "יח)", "עץ", "חיים", "היא", "למחזיקים", "בה", "ותומכיה", "מאושר"]
def paragraph9 : List String := ["רבי", "אליעזר", "בר", "ר'", "צדוק", "אומר", "עשה", "דברים", "לשם", "פעלם", "ודבר", "בהם", "לשמם", "אל", "תעשם", "עטרה", "להתגדל", "בהם", "ואל", "תעשם", "קורדום", "להיות", "עודר", "בו", "וקל", "וחומר", "ומה", "בלשצר", "שלא", "נשתמש", "אלא", "בכלי", "קדש", "שנעשו", "כלי", "חול", "נעקר", "מן", "העולם", "המשתמש", "בכתרה", "של", "תורה", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev regret (usedHisStanding couldHavePaid : Bool) := usedHisStanding && couldHavePaid
abbrev uprooted (usedHolyVessels usedCrownOfTorah : Bool) := usedHolyVessels || usedCrownOfTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 0).take 2 = ["ורבי", "טרפון"]) else
  if p = «belshatzar» then decide ((words.drop 131).take 1 = ["בלשצר"]) else
  false

theorem textualCase (u p : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «belshatzar» = true ∧
     (words.drop 36).take 7 = ["עשיר", "גדול", "הוה", "והוה", "ליה", "לפייסו", "בדמים"]) ∧
    (regret u p = true ↔ u = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «belshatzar» = true ∧
     (words.drop 143).take 8 = ["המשתמש", "בכתרה", "של", "תורה", "על", "אחת", "כמה", "וכמה"]) ∧
    (uprooted true c = true ∧ (uprooted false c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CrownNotToBeUsed
