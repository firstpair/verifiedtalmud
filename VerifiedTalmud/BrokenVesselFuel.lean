import VerifiedTalmud.Catalog
/-! 29a:7. A true flag marks a whole utensil, a false flag fragments of one. Let f be the wood that fell from the palm and p the prepared wood added in greater quantity, as in Rav Mattana’s report from Rav. -/
namespace Talmud.BrokenVesselFuel
open Catalog

def words : List String := ["א\"ל", "ר'", "שמואל", "בר", "בר", "חנה", "לרב", "יוסף", "לרבי", "יהודה", "דאמר", "מסיקין", "בכלים", "ואין", "מסיקין", "בשברי", "כלים", "כיון", "דאדליק", "בהו", "פורתא", "הוה", "ליה", "שברי", "כלים", "וכי", "קא", "מהפך", "באיסורא", "קא", "מהפך", "דעבד", "כדרב", "מתנה", "דאמר", "רב", "מתנה", "אמר", "רב", "עצים", "שנשרו", "מן", "הדקל", "לתנור", "ביו\"ט", "מרבה", "עצים", "מוכנין", "ומסיקן"]

abbrev mayBurn (whole : Bool) := whole

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["לרבי", "יהודה"]) else
  if p = «rav-matenah» then decide ((words.drop 32).take 2 = ["כדרב", "מתנה"]) else
  if p = «rav» then decide ((words.drop 37).take 3 = ["אמר", "רב", "עצים"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 6 = ["מסיקין", "בכלים", "ואין", "מסיקין", "בשברי", "כלים"]) ∧
    (mayBurn w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f p : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 4 = ["מרבה", "עצים", "מוכנין", "ומסיקן"]) ∧
    (f < p → 2*f < f + p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BrokenVesselFuel
