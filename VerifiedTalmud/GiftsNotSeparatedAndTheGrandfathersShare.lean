import VerifiedTalmud.Catalog
/-! 11a:23–26. One might have said gifts not yet separated are as though not separated; Rav Naḥman treats them as separated when inherited from a priestly grandfather. The second flag marks that inheritance. The tithes can be taken from the produce itself, while for the donkey a lamb must be brought from elsewhere; the second flag marks that need. -/
namespace Talmud.GiftsNotSeparatedAndTheGrandfathersShare
open Catalog

def paragraph23 : List String := ["וצריכא", "דאי", "אשמועינן", "קמייתא", "משום", "דקא", "מפריש", "וקאי"]
def paragraph24 : List String := ["אבל", "הכא", "מתנות", "שלא", "הורמו", "כמי", "שלא", "הורמו", "דמיין", "אימא", "לא"]
def paragraph25 : List String := ["ואי", "אשמועינן", "הכא", "דאפשר", "לעשורי", "מיניה", "וביה", "דהא", "מנח", "אבל", "התם", "כיון", "דשה", "מעלמא", "בעי", "אתויי", "ומפריש", "וקאי", "אימא", "לא", "צריכא"]
def paragraph26 : List String := ["אמר", "רבי", "שמואל", "בר", "נתן", "אמר", "רבי", "חנינא", "הלוקח", "טבלים"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26
abbrev treatedAsSeparated (separated grandfatherPriest : Bool) := separated || grandfatherPriest
abbrev tithesFromItself (produceAtHand lambFromElsewhere : Bool) := produceAtHand && !lambFromElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-natan» then decide ((words.drop 42).take 3 = ["שמואל", "בר", "נתן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 47).take 2 = ["חנינא", "הלוקח"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rebbi-samuel-b-natan» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 10).take 7 = ["מתנות", "שלא", "הורמו", "כמי", "שלא", "הורמו", "דמיין"]) ∧
    (treatedAsSeparated false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-samuel-b-natan» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 22).take 4 = ["דאפשר", "לעשורי", "מיניה", "וביה"]) ∧
    (tithesFromItself p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GiftsNotSeparatedAndTheGrandfathersShare
