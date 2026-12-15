import VerifiedTalmud.Catalog
/-! 69b:1–2. First flag: the fetus has hooves; second: it was found in a cow’s womb. The objection requires hooves, which the dove-shaped fetus lacks. Whatever is found inside a kosher animal may be eaten, so a fetus in a cow’s womb is permitted whatever its hooves. -/
namespace Talmud.HoovesInsideTheCowsWomb
open Catalog

def paragraph1 : List String := ["בעינא", "פרסות", "וליכא"]
def paragraph2 : List String := ["אלא", "מעתה", "קלוט", "במעי", "פרה", "ליתסר", "הא", "תנא", "דבי", "ר'", "ישמעאל", "כרבי", "שמעון", "בן", "יוחי", "(דברים", "יד,", "ו)", "פרסה", "בבהמה", "תאכלו"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (hasHooves inCowWomb : Bool) : Bool := hasHooves || inCowWomb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 11).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 4 = ["כרבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["בעינא", "פרסות", "וליכא"]) ∧
    (permitted true w = true ∧ permitted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 3 = ["פרסה", "בבהמה", "תאכלו"]) ∧
    (permitted h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HoovesInsideTheCowsWomb
