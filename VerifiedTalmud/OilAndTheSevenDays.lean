import VerifiedTalmud.Catalog
/-! 11b:8. In a balance model beginning and ending at twelve logs, any positive quantity consumed must be matched exactly. This describes the reported preservation without assigning it a mechanism. If equal whole units are used on each of Aaron’s seven days of installation, an unchanged balance without replacement is possible only at zero use. No rate of use is attributed to the text. -/
namespace Talmud.OilAndTheSevenDays
open Catalog

def words : List String := ["אמר", "לו", "רבי", "יהודה", "וכי", "נס", "אחד", "נעשה", "בשמן", "המשחה", "והלא", "תחלתו", "שנים", "עשר", "לוגין", "וממנו", "היה", "נמשח", "משכן", "וכליו", "אהרן", "ובניו", "כל", "שבעת", "ימי", "המלואים", "וכולו", "קיים", "לעתיד", "לבוא", "שנאמר", "(שמות", "ל,", "לא)", "שמן", "משחת", "קדש", "יהיה", "זה", "לי", "לדורותיכם"]

def unchanged (used restored : Nat) := 12 + restored = 12 + used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 20).take 1 = ["אהרן"]) else
  false

theorem textualCase (u r : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 11).take 4 = ["תחלתו", "שנים", "עשר", "לוגין"] ∧
     (words.drop 20).take 6 = ["אהרן", "ובניו", "כל", "שבעת", "ימי", "המלואים"] ∧
     (words.drop 26).take 4 = ["וכולו", "קיים", "לעתיד", "לבוא"]) ∧
    (unchanged u r → r = u ∧ (0 < u → 0 < r)) := by
  refine ⟨by decide, ?_⟩
  unfold unchanged
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 4).take 6 = ["וכי", "נס", "אחד", "נעשה", "בשמן", "המשחה"] ∧
     (words.drop 22).take 4 = ["כל", "שבעת", "ימי", "המלואים"] ∧
     (words.drop 26).take 4 = ["וכולו", "קיים", "לעתיד", "לבוא"]) ∧
    (unchanged (7*n) 0 ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold unchanged
  omega

end Talmud.OilAndTheSevenDays
