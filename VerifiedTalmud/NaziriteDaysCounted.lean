import VerifiedTalmud.Catalog
/-! 19a:7–8. The flags record the first sprinkling, the second and the immersion after leaving the cemetery. The Gemara reads the Mishnah as including the case of re-entry. -/
namespace Talmud.NaziriteDaysCounted
open Catalog

def paragraph7 : List String := ["יצא", "ונכנס", "עולין", "לו", "מן", "המנין:", "קתני", "עולין", "לו", "מן", "המנין", "משום", "דיצא", "חל", "עליה", "נזירות", "אמר", "שמואל", "כגון", "שיצא", "והזה", "ושנה", "וטבל"]
def paragraph8 : List String := ["אלא", "נכנס", "הוא", "דעולין", "לו", "מן", "המנין", "לא", "נכנס", "אין", "עולין", "לו", "מן", "המנין", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "יצא", "אלא", "אפילו", "נכנס", "עולין", "לו", "מן", "המנין"]

def words : List String := paragraph7 ++ paragraph8
abbrev purified (sprinkled repeated immersed : Bool) := sprinkled && repeated && immersed
abbrev counted (_reentered : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 5 = ["כגון", "שיצא", "והזה", "ושנה", "וטבל"]) ∧
    (purified a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 10 = ["לא", "מיבעיא", "יצא", "אלא", "אפילו", "נכנס", "עולין", "לו", "מן", "המנין"]) ∧
    (counted a = counted (!a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NaziriteDaysCounted
