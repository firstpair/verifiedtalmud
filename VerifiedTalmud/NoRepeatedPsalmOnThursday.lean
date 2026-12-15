import VerifiedTalmud.Catalog
/-! 30b:12–13. Rav Aḥa bar Huna (rav-aha-b-rav-huna, which covers this spelling) objected from the baraita. One would repeat the section at the additional offering. The first flag is that Rosh HaShana fell on Thursday; the second that the witnesses came early. -/
namespace Talmud.NoRepeatedPsalmOnThursday
open Catalog

def paragraph12 : List String := ["מתיב", "רב", "אחא", "בר", "הונא", "תמיד", "של", "ראש", "השנה", "שחרית", "קרב", "כהלכתו", "במוסף", "מהו", "אומר", "(תהלים", "פא,", "ב)", "הרנינו", "לאלהים", "עוזנו", "הריעו", "לאלהי", "יעקב", "במנחה", "מהו", "אומר", "(תהלים", "כט,", "ח)", "קול", "ה'", "יחיל", "מדבר"]
def paragraph13 : List String := ["ובזמן", "שחל", "ראש", "השנה", "להיות", "בחמישי", "בשבת", "שהשירה", "שלו", "הרנינו", "לאלהים", "עוזנו", "לא", "היה", "אומר", "בשחרית", "הרנינו", "מפני", "שחוזר", "וכופל", "את", "הפרק"]

def words : List String := paragraph12 ++ paragraph13
abbrev objector : Person := «rav-aha-b-rav-huna»
abbrev sayHarninuMorning (thursday witnessesEarly : Bool) : Bool := !(thursday && witnessesEarly)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "אחא", "בר", "הונא"]) ∧
    (objector = «rav-aha-b-rav-huna» ∧ sayHarninuMorning true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 46).take 10 = ["לא", "היה", "אומר", "בשחרית", "הרנינו", "מפני", "שחוזר", "וכופל", "את", "הפרק"]) ∧
    (sayHarninuMorning true true = false ∧ sayHarninuMorning false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoRepeatedPsalmOnThursday
