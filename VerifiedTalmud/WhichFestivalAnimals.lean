import VerifiedTalmud.Catalog
/-! 44b:13–14. The answer selects the New Moon and Shavuot offerings prescribed in Numbers. Among these candidates the ordinance language required for Sukkot rules it out of this interpretation. -/
namespace Talmud.WhichFestivalAnimals
open Catalog

def paragraph13 : List String := ["גמ׳", "הני", "פרים", "וכבשים", "דהיכא", "אילימא", "דחג", "(במדבר", "כט,", "ו)", "כמשפט", "כמשפטם", "כתיב", "בהו"]
def paragraph14 : List String := ["אלא", "דר\"ח", "ועצרת", "דחומש", "הפקודים"]

def words : List String := paragraph13 ++ paragraph14
inductive Occasion where
  | newMoon | shavuot | sukkot
  deriving DecidableEq
def fitsReading : Occasion → Bool
  | .newMoon | .shavuot => true
  | _ => false

theorem textualCase (x : Occasion) :
    ((words.drop 14).take 5 = ["אלא", "דר\"ח", "ועצרת", "דחומש", "הפקודים"]) ∧
    (fitsReading x = true ↔ x = .newMoon ∨ x = .shavuot) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [fitsReading]

theorem consequence (x : Occasion) :
    ((words.drop 5).take 2 = ["אילימא", "דחג"] ∧
     (words.drop 10).take 4 = ["כמשפט", "כמשפטם", "כתיב", "בהו"]) ∧
    (fitsReading x = false ↔ x = .sukkot) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [fitsReading]

end Talmud.WhichFestivalAnimals
