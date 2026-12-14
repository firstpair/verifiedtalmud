import VerifiedTalmud.Catalog
/-! 77b:4–5. The first flag records that the victim held a shield when the arrow was released. Rava exempts the thrower because the arrow was blocked at that moment. In the second case the victim had healing herbs at the moment of release. The model ignores who scattered them afterwards, as Rava does. -/
namespace Talmud.ShieldAtRelease
open Catalog

def paragraph4 : List String := ["ואמר", "רבא", "זרק", "חץ", "ותריס", "בידו", "ובא", "אחר", "ונטלו", "ואפילו", "הוא", "קדם", "ונטלו", "פטור", "דבעידנא", "דשדייה", "ביה", "מיפסק", "פיסקיה", "גיריה"]
def paragraph5 : List String := ["ואמר", "רבא", "זרק", "בו", "חץ", "וסמנין", "בידו", "ובא", "אחר", "ופיזרן", "ואפי'", "הוא", "קדם", "ופיזרן", "פטור", "דבעידנא", "דשדא", "ביה", "יכול", "להתרפאות", "הוה"]

def words : List String := paragraph4 ++ paragraph5
abbrev liable (coveredAtRelease : Bool) (_removedByThrower : Bool) := !coveredAtRelease

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["דבעידנא", "דשדייה", "ביה", "מיפסק", "פיסקיה", "גיריה"]) ∧
    (liable c r = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (c a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["הוא", "קדם", "ופיזרן", "פטור"] ∧
     (words.drop 35).take 6 = ["דבעידנא", "דשדא", "ביה", "יכול", "להתרפאות", "הוה"]) ∧
    (liable c a = liable c b) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> cases b <;> decide

end Talmud.ShieldAtRelease
