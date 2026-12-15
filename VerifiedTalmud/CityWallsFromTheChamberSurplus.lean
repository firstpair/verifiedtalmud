import VerifiedTalmud.Catalog
/-! 54a:5. Need 0 is the city wall, 1 its towers, 2 all other needs of the city; the flag marks the mishna’s author. The mishna pays for all of them from the surplus. The flag is as before. The Gemara answers that it is Rabbi Yehuda, on whose view the old shekels were not given for personal benefit. -/
namespace Talmud.CityWallsFromTheChamberSurplus
open Catalog

def words : List String := ["ואמאי", "נימא", "הואיל", "וניתנו", "ליהנות", "לפי", "שלא", "ניתנה", "תורה", "למלאכי", "השרת", "דהא", "חומת", "העיר", "ומגדלותיה", "משירי", "הלשכה", "אתו", "דתנן", "חומת", "העיר", "ומגדלותיה", "וכל", "צרכי", "העיר", "באין", "משירי", "הלשכה", "לא", "תימא", "ר\"מ", "אלא", "אימא", "ר'", "יהודה"]

abbrev fromSurplus (yehuda : Bool) (need : Nat) : Bool := yehuda && need ≤ 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 9 = ["חומת", "העיר", "ומגדלותיה", "וכל", "צרכי", "העיר", "באין", "משירי", "הלשכה"]) ∧
    (fromSurplus true 0 = true ∧ fromSurplus true 2 = true ∧ fromSurplus y 3 = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["אלא", "אימא", "ר'", "יהודה"]) ∧
    (fromSurplus y 1 = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.CityWallsFromTheChamberSurplus
