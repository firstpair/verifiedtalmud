import VerifiedTalmud.Catalog
/-! 109b:1. Count one fault for vowing and a second for fulfilling the vow. Without a vow nothing is counted. The second comparison presupposes the first, since only an existing vow can be fulfilled. -/
namespace Talmud.VowAsAltar
open Catalog

def words : List String := ["ואמר", "רבי", "אבהו", "אתיא", "רדיפה", "רדיפה", "כתיב", "הכא", "(תהלים", "לד,", "טו)", "בקש", "שלום", "ורדפהו", "וכתיב", "התם", "(משלי", "כא,", "כא)", "רודף", "צדקה", "וחסד", "ימצא", "חיים", "צדקה", "וכבוד:", "בהפרת", "נדרים", "כרבי", "נתן", "דתניא", "רבי", "נתן", "אומר", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "הקריב", "עליה", "קרבן"]

abbrev fault (vowed kept : Bool) : Nat := (if vowed then 1 else 0) + (if vowed && kept then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 29).take 1 = ["נתן"]) else
  false

theorem textualCase (v k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 34).take 4 = ["הנודר", "כאילו", "בנה", "במה"]) ∧
    (fault v k = 0 ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases k <;> decide

theorem consequence (v k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 38).take 4 = ["והמקיימו", "כאילו", "הקריב", "עליה"]) ∧
    (fault v k = 2 ↔ v = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases k <;> decide

end Talmud.VowAsAltar
