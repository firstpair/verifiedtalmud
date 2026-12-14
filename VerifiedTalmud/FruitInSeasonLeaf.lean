import VerifiedTalmud.Catalog
/-! 19b:3. A true flag means the fruit is given in its season, read by Rava as a condition. The second case falls under the verse about the wicked, for learner and teacher alike. -/
namespace Talmud.FruitInSeasonLeaf
open Catalog

def words : List String := ["(תהלים", "א,", "ג)", "אשר", "פריו", "יתן", "בעתו", "אמר", "רבא", "אם", "פריו", "יתן", "בעתו", "ועלהו", "לא", "יבול", "ואם", "לאו", "על", "הלומד", "ועל", "המלמד", "עליהם", "הכתוב", "אומר", "לא", "כן", "הרשעים", "כי", "אם", "וגו'"]

abbrev leafLasts (inSeason : Bool) := inSeason

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["אם", "פריו", "יתן", "בעתו", "ועלהו", "לא", "יבול"]) ∧
    (leafLasts s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["ואם", "לאו", "על", "הלומד", "ועל", "המלמד"]) ∧
    (leafLasts a ≠ leafLasts b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FruitInSeasonLeaf
