import VerifiedTalmud.Catalog
/-! 19a:19. The pair records availability of ḥalitza and of levirate marriage. The first widow is exempt as the wife of a brother who was not his contemporary. This is the case where the brother was born before any levirate betrothal was performed. -/
namespace Talmud.BrotherBornBeforeBetrothal
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "פפא", "ותיובתא", "דר'", "אושעיא", "שני", "אחים", "בעולם", "אחד", "ומת", "אחד", "מהם", "בלא", "ולד", "ועמד", "השני", "הזה", "לעשות", "מאמר", "ביבמתו", "ולא", "הספיק", "לעשות", "בה", "מאמר", "עד", "שנולד", "לו", "אח", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "או", "חולצת", "או", "מתייבמת"]

abbrev options (first : Bool) : Bool × Bool := (!first, !first)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 1 = ["פפא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 1 = ["אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 32).take 8 = ["הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו"]) ∧
    (options true = (false, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 40).take 5 = ["ושניה", "או", "חולצת", "או", "מתייבמת"]) ∧
    (options f = (true, true) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BrotherBornBeforeBetrothal
