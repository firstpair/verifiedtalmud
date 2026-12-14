import VerifiedTalmud.Catalog
/-! 140b:10–11. The advice is for a student of the academy who has no oil. He says the neck has three kinds of meat. Each is counted once. -/
namespace Talmud.StudentWithoutOil
open Catalog

def paragraph10 : List String := ["ואמר", "רב", "חסדא", "בר", "בי", "רב", "דלית", "ליה", "משחא", "נימשי", "במיא", "דחריצי"]
def paragraph11 : List String := ["ואמר", "רב", "חסדא", "בר", "בי", "רב", "דזבין", "אומצא", "ליזבין", "אונקא", "דאית", "ביה", "תלתא", "מיני", "בישרא"]

def words : List String := paragraph10 ++ paragraph11
abbrev usesDitchWater (student hasOil : Bool) := student && !hasOil

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "חסדא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 6 = ["דלית", "ליה", "משחא", "נימשי", "במיא", "דחריצי"]) ∧
    (usesDitchWater true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 20).take 7 = ["ליזבין", "אונקא", "דאית", "ביה", "תלתא", "מיני", "בישרא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StudentWithoutOil
