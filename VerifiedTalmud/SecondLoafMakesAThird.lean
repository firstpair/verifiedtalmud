import VerifiedTalmud.Catalog
/-! 18a:7. The verse reads it shall make others impure: anything inside the vessel passes impurity on. Food of degree d makes what it touches degree d + 1. On that day Rabbi Akiva taught that a loaf of second-degree impurity makes a third degree even in non-sacred food. -/
namespace Talmud.SecondLoafMakesAThird
open Catalog

def words : List String := ["דתנן", "בו", "ביום", "דרש", "ר\"ע", "(ויקרא", "יא,", "לג)", "וכל", "כלי", "חרש", "אשר", "יפול", "מהם", "וגו'", "אינו", "אומר", "טמא", "אלא", "יטמא", "יטמא", "אחרים", "לימד", "על", "ככר", "שני", "שעושה", "שלישי", "בחולין"]

abbrev makes (d : Nat) : Nat := d + 1
abbrev taught (p : Person) : Bool := decide (p = «rabbi-akiva») && decide (makes 2 = 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 5 = ["אינו", "אומר", "טמא", "אלא", "יטמא"]) ∧
    (makes d = d + 1) := by
  refine ⟨by decide, ?_⟩
  unfold makes
  omega

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 7 = ["לימד", "על", "ככר", "שני", "שעושה", "שלישי", "בחולין"]) ∧
    (taught «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondLoafMakesAThird
