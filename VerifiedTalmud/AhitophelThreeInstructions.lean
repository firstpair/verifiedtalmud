import VerifiedTalmud.Catalog
/-! 147a:10. Count quarrels, rebellion against the house of David and the weather sign of the festival once each. The flags record a clear sky and a north wind. Mar Zutra’s variant reading, cloudy, is reconciled by counting a cloudy day with a north wind as clear. -/
namespace Talmud.AhitophelThreeInstructions
open Catalog

def words : List String := ["ת\"ר", "שלשה", "דברים", "צוה", "אחיתופל", "את", "בניו", "אל", "תהיו", "במחלוקת", "ואל", "תמרדו", "במלכות", "בית", "דוד", "ויום", "טוב", "של", "עצרת", "ברור", "זרעו", "חטים", "מר", "זוטרא", "אמר", "בלול", "איתמר", "אמרי", "נהרדעי", "משמיה", "דר'", "יעקב", "לא", "ברור", "ברור", "ממש", "ולא", "בלול", "בלול", "ממש", "אלא", "אפילו", "בלול", "ורוח", "צפונית", "מנשבתו", "זה", "הוא", "ברור"]

abbrev clearSign (clear northWind : Bool) := clear || northWind

def inPassage (p : Person) : Bool :=
  if p = «achitofel» then decide ((words.drop 4).take 1 = ["אחיתופל"]) else
  if p = «king-david» then decide ((words.drop 14).take 1 = ["דוד"]) else
  if p = «mar-zutra» then decide ((words.drop 23).take 1 = ["זוטרא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «achitofel» = true ∧
     inPassage «king-david» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 1).take 6 = ["שלשה", "דברים", "צוה", "אחיתופל", "את", "בניו"] ∧
     (words.drop 7).take 3 = ["אל", "תהיו", "במחלוקת"] ∧
     (words.drop 10).take 5 = ["ואל", "תמרדו", "במלכות", "בית", "דוד"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c n : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «king-david» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 41).take 8 = ["אפילו", "בלול", "ורוח", "צפונית", "מנשבתו", "זה", "הוא", "ברור"]) ∧
    (clearSign c n = false ↔ c = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> decide

end Talmud.AhitophelThreeInstructions
