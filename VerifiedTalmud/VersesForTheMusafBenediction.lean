import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39b:11–12. The first flag marks the additional prayer, the second Shabbat. The first flag marks verses that begin with blessings of God, the second a verse that blesses the people, which is omitted, as Yehuda son of Rabbi Shimon ben Pazi says. -/
namespace Talmud.VersesForTheMusafBenediction
open Catalog

def paragraph11 : List String := ["במוספי", "דשבתא", "מה", "הן", "אומרים", "אמר", "רבי", "אסי", "(תהלים", "קלד,", "א)", "שיר", "המעלות", "הנה", "ברכו", "את", "ה'", "כל", "עבדי", "ה'", "וגו'", "שאו", "ידיכם", "קדש", "וברכו", "את", "ה'", "(תהלים", "קלה,", "כא)", "ברוך", "ה'", "מציון", "שוכן", "ירושלים", "הללויה"]
def paragraph12 : List String := ["ולימא", "נמי", "(תהלים", "קלד,", "ג)", "יברכך", "ה'", "מציון", "דכתיב", "בההוא", "עניינא", "אמר", "יהודה", "בריה", "דר\"ש", "בן", "פזי", "מתוך", "שהתחיל", "בברכותיו", "של", "הקב\"ה", "מסיים", "בברכותיו", "של", "הקב\"ה"]

def words : List String := paragraph11 ++ paragraph12
abbrev songOfAscents (musaf shabbat : Bool) := musaf && shabbat
abbrev omitThirdVerse (beginsWithGodsBlessing thirdBlessesPeople : Bool) := beginsWithGodsBlessing && thirdBlessesPeople

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "אסי"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 48).take 5 = ["יהודה", "בריה", "דר\"ש", "בן", "פזי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 11).take 5 = ["שיר", "המעלות", "הנה", "ברכו", "את"]) ∧
    (songOfAscents true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 53).take 3 = ["מתוך", "שהתחיל", "בברכותיו"]) ∧
    (omitThirdVerse true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VersesForTheMusafBenediction
