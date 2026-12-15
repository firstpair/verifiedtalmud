import VerifiedTalmud.Catalog
/-! 11b:11. The first flag marks a view that takes the minority into account, the second that each animal has been fully checked. ר"מ is read as Rabbi Meir. Whoever considers the minority could eat only meat that was fully checked. The flags are as before. Since a slaughtered animal cannot be checked for a perforation at the place of the cut, Rabbi Meir would not eat meat at all; one who follows the majority may eat it. -/
namespace Talmud.MeirsMinorityAndMeat
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "לר\"מ", "דחייש", "למיעוטא", "הכי", "נמי", "דלא", "אכיל", "בישרא", "וכי", "תימא", "הכי", "נמי"]

abbrev mayEatMeat (concernsMinority everyAnimalChecked : Bool) : Bool := !concernsMinority || everyAnimalChecked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["לר\"מ", "דחייש", "למיעוטא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["לר\"מ", "דחייש", "למיעוטא"]) ∧
    (mayEatMeat true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["הכי", "נמי", "דלא", "אכיל", "בישרא"]) ∧
    (mayEatMeat true false = false ∧ mayEatMeat false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MeirsMinorityAndMeat
