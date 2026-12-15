import VerifiedTalmud.Catalog
/-! 45b:6. It is the artery in the fat on the sides. The first flag is that the artery lies on the walls of the lung; the second that it lies in the fat. Rabba bar Yitzḥak is the catalog entry under that title. Not the ribs but the sides of the lung, so an artery that is not on the lung wall is not the aorta. -/
namespace Talmud.ArteryInTheFatOnTheLungs
open Catalog

def words : List String := ["הי", "ניהו", "קנה", "הלב", "אמר", "רבה", "בר", "יצחק", "אמר", "רב", "חלב", "שעל", "גבי", "דפנות", "דפנות", "סלקא", "דעתך", "אלא", "שעל", "גבי", "דופני", "ריאה"]

abbrev isAorta (onLungWall inFat : Bool) : Bool := onLungWall && inFat

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-toviya-b-yitzhak» then decide ((words.drop 5).take 3 = ["רבה", "בר", "יצחק"]) else
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabba-b-toviya-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["חלב", "שעל", "גבי", "דפנות"]) ∧
    (isAorta w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabba-b-toviya-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 5 = ["אלא", "שעל", "גבי", "דופני", "ריאה"]) ∧
    (isAorta false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ArteryInTheFatOnTheLungs
