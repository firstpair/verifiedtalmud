import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:20–21. Forty days, calling for anyone who knew a reason to acquit him; the baraita treats the search for merit as normal procedure. Yeshu is identified with the catalog’s Yeshu ben Pandera, an assumption. Ulla: one does not; Yeshu was different because he was close to the government. The first flag marks an inciter, the second closeness to royalty. -/
namespace Talmud.CrierFortyDaysForYeshu
open Catalog

def paragraph20 : List String := ["וכרוז", "יוצא", "לפניו", "לפניו", "אין", "מעיקרא", "לא", "והתניא", "בערב", "הפסח", "תלאוהו", "לישו", "והכרוז", "יוצא", "לפניו", "מ'", "יום", "ישו", "יוצא", "ליסקל", "על", "שכישף", "והסית", "והדיח", "את", "ישראל", "כל", "מי", "שיודע", "לו", "זכות", "יבא", "וילמד", "עליו", "ולא", "מצאו", "לו", "זכות", "ותלאוהו", "בערב", "הפסח"]
def paragraph21 : List String := ["אמר", "עולא", "ותסברא", "בר", "הפוכי", "זכות", "הוא", "מסית", "הוא", "ורחמנא", "אמר", "(דברים", "יג,", "ט)", "לא", "תחמול", "ולא", "תכסה", "עליו", "אלא", "שאני", "ישו", "דקרוב", "למלכות", "הוה"]

def words : List String := paragraph20 ++ paragraph21
abbrev crierDays : Nat := 40
abbrev seekMerit (inciter nearRoyalty : Bool) : Bool := !inciter || nearRoyalty

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 41).take 2 = ["אמר", "עולא"]) else
  if p = «yeshu-b-pandera» then decide ((words.drop 10).take 2 = ["תלאוהו", "לישו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «yeshu-b-pandera» = true ∧
     (words.drop 26).take 8 = ["כל", "מי", "שיודע", "לו", "זכות", "יבא", "וילמד", "עליו"]) ∧
    (crierDays = 40 ∧ seekMerit false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «yeshu-b-pandera» = true ∧
     (words.drop 61).take 5 = ["שאני", "ישו", "דקרוב", "למלכות", "הוה"]) ∧
    (seekMerit true true = true ∧ seekMerit true false = false ∧ seekMerit false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CrierFortyDaysForYeshu
