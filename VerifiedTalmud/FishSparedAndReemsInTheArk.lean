import VerifiedTalmud.Catalog
/-! 113b:6–7. The first flag says the creature lived on dry land, the second that it was in the ark; Rav Ḥisda derives from “all that was on dry land died” that the fish were spared. The flag says the statement concerns the fish. Rav Ḥisda speaks of the fish; Rabbi Yannai says young re’em cubs were brought into the ark. -/
namespace Talmud.FishSparedAndReemsInTheArk
open Catalog

def paragraph6 : List String := ["ואמאי", "קרי", "ליה", "חרבה", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "בדור", "המבול", "לא", "נגזרה", "גזרה", "על", "דגים", "שבים", "שנאמר", "מכל", "אשר", "בחרבה", "מתו", "ולא", "דגים", "שבים"]
def paragraph7 : List String := ["בשלמא", "למ\"ד", "לא", "ירד", "מבול", "לא\"י", "היינו", "דקם", "רימא", "התם", "אלא", "למ\"ד", "ירד", "רימא", "היכא", "קם", "א\"ר", "ינאי", "גוריות", "הכניסו", "בתיבה"]

def words : List String := paragraph6 ++ paragraph7
abbrev perished (onDryLand inArk : Bool) : Bool := onDryLand && !inArk
abbrev source (p : Person) (aboutFish : Bool) : Bool := if p = «rav-chisda» then aboutFish else !aboutFish

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 42).take 1 = ["ינאי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 8 = ["בדור", "המבול", "לא", "נגזרה", "גזרה", "על", "דגים", "שבים"]) ∧
    (perished a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 43).take 3 = ["גוריות", "הכניסו", "בתיבה"]) ∧
    (source «rav-chisda» b = b ∧ source «rabbi-yannai» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FishSparedAndReemsInTheArk
