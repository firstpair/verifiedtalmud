import VerifiedTalmud.Catalog
/-! 82b:14–15. The first flag marks lashes for a sin punishable by karet, as Rabbi Yirmeya says in the name of Reish Lakish; the second marks a repeat offence. Such a man is already liable to death. The objector is Rav Aḥa bar Huna in the English; the Hebrew of these paragraphs does not name him. The first flag marks a service vessel of the Temple; the second marks a kasva. Only a Temple vessel brings the zealots’ blow. -/
namespace Talmud.KippaAndKasvaForTheZealots
open Catalog

def paragraph14 : List String := ["מי", "איכא", "מידי", "דרחמנא", "פטריה", "ואנן", "ניקום", "וניקטול", "ליה", "ולא", "והתנן", "מי", "שלקה", "ושנה", "ב\"ד", "מכניסין", "אותו", "לכיפה", "רחמנא", "פטריה", "ואנן", "קטלינן", "ליה", "האמר", "ר'", "ירמיה", "אמר", "ר\"ל", "במלקות", "של", "כריתות", "עסקינן", "דגברא", "בר", "קטלא", "הוא"]
def paragraph15 : List String := ["והא", "גונב", "הקסוה", "האמר", "רב", "יהודה", "בכלי", "שרת", "עסקינן", "ורמיזא", "(במדבר", "ד,", "כ)", "לא", "יבואו", "לראות", "כבלע", "את", "הקדש", "ומתו"]

def words : List String := paragraph14 ++ paragraph15
abbrev executedDespiteExemption (flaggedForKaret repeated : Bool) := flaggedForKaret && repeated
abbrev zealotsStrikeThief (serviceVessel kasva : Bool) := serviceVessel && kasva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 24).take 3 = ["ר'", "ירמיה", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 39).take 3 = ["האמר", "רב", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 28).take 4 = ["במלקות", "של", "כריתות", "עסקינן"]) ∧
    (executedDespiteExemption true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 42).take 3 = ["בכלי", "שרת", "עסקינן"]) ∧
    (zealotsStrikeThief s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KippaAndKasvaForTheZealots
