import VerifiedTalmud.Catalog
/-! 23b:1–2. The first flag marks a wall made of a living animal, the second Rabbi Meir’s view. Once the animal dies it contracts, and the owner does not notice. The flags are as before. Abaye attributes the concern about death to Rabbi Meir and not to Rabbi Yehuda, so on Rabbi Yehuda’s view any such wall is valid; the Gemara then questions this from the mishna on a priest’s wife. -/
namespace Talmud.LivingAnimalAsSukkaWall
open Catalog

def paragraph1 : List String := ["וכיון", "דמייתא", "כווצא", "ולאו", "אדעתיה"]
def paragraph2 : List String := ["ומי", "אמר", "אביי", "ר\"מ", "חייש", "למיתה", "ור'", "יהודה", "לא", "חייש", "והתנן", "בת", "ישראל", "שנשאת", "לכהן", "והלך", "בעלה", "למדינת", "הים", "אוכלת", "בתרומה", "בחזקת", "שהוא", "קיים"]

def words : List String := paragraph1 ++ paragraph2
abbrev sukkaWallValid (animalWall followsMeir : Bool) : Bool := !animalWall || !followsMeir

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 3 = ["ומי", "אמר", "אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 3 = ["אביי", "ר\"מ", "חייש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 4 = ["ור'", "יהודה", "לא", "חייש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["וכיון", "דמייתא", "כווצא"]) ∧
    (sukkaWallValid true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["ור'", "יהודה", "לא", "חייש"]) ∧
    (sukkaWallValid a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LivingAnimalAsSukkaWall
