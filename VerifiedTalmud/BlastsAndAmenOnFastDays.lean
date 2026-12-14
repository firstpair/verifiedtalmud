import VerifiedTalmud.Catalog
/-! 16b:5–7. The blessings are numbered in order; the paragraph gives the second, about the Red Sea, with the wavering blast, and says the calls alternate. Outside the Temple only. The verse in Nehemiah is read to require a praise of its own for every blessing. -/
namespace Talmud.BlastsAndAmenOnFastDays
open Catalog

def paragraph5 : List String := ["וחוזר", "ואומר", "מי", "שענה", "את", "אבותינו", "על", "ים", "סוף", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "זוכר", "הנשכחות", "והן", "עונין", "אחריו", "אמן", "וחזן", "הכנסת", "אומר", "להם", "הריעו", "בני", "אהרן", "הריעו", "וכן", "בכל", "ברכה", "וברכה", "באחת", "אומר", "תקעו", "ובאחת", "אומר", "הריעו:"]
def paragraph6 : List String := ["במה", "דברים", "אמורים", "בגבולין", "אבל", "במקדש", "אינו", "כן", "לפי", "שאין", "עונין", "אמן", "במקדש", "ומנין", "שאין", "עונין", "אמן", "במקדש"]
def paragraph7 : List String := ["שנאמר", "(נחמיה", "ט,", "ה)", "קומו", "ברכו", "את", "ה'", "אלהיכם", "מן", "העולם", "עד", "העולם", "ויברכו", "שם", "כבודך", "ומרומם", "על", "כל", "ברכה", "ותהלה", "יכול", "על", "כל", "ברכות", "כולן", "לא", "תהא", "אלא", "תהלה", "אחת", "ת\"ל", "ומרומם", "על", "כל", "ברכה", "ותהלה", "על", "כל", "ברכה", "תן", "לו", "תהלה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev call (blessing : Nat) : String := if blessing % 2 = 1 then "תקעו" else "הריעו"
abbrev answersAmen (inTemple fastDayBlessing : Bool) := fastDayBlessing && !inTemple

theorem textualCase  :
    ((words.drop 28).take 4 = ["הריעו", "בני", "אהרן", "הריעו"] ∧
     (words.drop 36).take 6 = ["באחת", "אומר", "תקעו", "ובאחת", "אומר", "הריעו:"]) ∧
    (call 1 = "תקעו" ∧ call 2 = "הריעו" ∧ call 3 = "תקעו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 42).take 13 = ["במה", "דברים", "אמורים", "בגבולין", "אבל", "במקדש", "אינו", "כן", "לפי", "שאין", "עונין", "אמן", "במקדש"] ∧
     (words.drop 97).take 6 = ["על", "כל", "ברכה", "תן", "לו", "תהלה"]) ∧
    (answersAmen t true = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BlastsAndAmenOnFastDays
