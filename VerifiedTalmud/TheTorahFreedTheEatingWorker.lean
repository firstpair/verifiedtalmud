import VerifiedTalmud.Catalog
/-! 2:4:8. The first flag says he eats by the Torah’s permission to workers, the second that he makes a fixed meal. A fixed meal ordinarily obligates tithing. Rebbi Jonah says the Torah freed him: one eating by Torah right is exempt, whatever kind of meal it is. -/
namespace Talmud.TheTorahFreedTheEatingWorker
open Catalog

def words : List String := ["לֹא", "צְרִיכָא", "הָאוֹכֵל", "מִן", "הַתּוֹרָה", "יְהֵא", "חַיָיב.", "אָמַר", "רִבִּי", "יוֹנָה", "הַתּוֹרָה", "פָטְרָה", "אוֹתוֹ."]

abbrev mustTithe (byTorahRight fixedMeal : Bool) : Bool := !byTorahRight && fixedMeal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 2).take 5 = ["הָאוֹכֵל", "מִן", "הַתּוֹרָה", "יְהֵא", "חַיָיב."]) ∧
    (mustTithe false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 7).take 6 = ["אָמַר", "רִבִּי", "יוֹנָה", "הַתּוֹרָה", "פָטְרָה", "אוֹתוֹ."]) ∧
    (mustTithe true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheTorahFreedTheEatingWorker
