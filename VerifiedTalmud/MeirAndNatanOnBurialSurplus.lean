import VerifiedTalmud.Catalog
/-! 48a:19. Outcomes are numbers: 0 leaves the money until Elijah comes, 1 builds a monument on the grave. Rabbi Meir (ר״מ) is unsure whether the surplus is covered by the prohibition, so it is left untouched. Rabbi Natan (the Tanna, catalog rabbi-natan-habavli) holds the surplus is certainly covered, so a monument is built on the grave. -/
namespace Talmud.MeirAndNatanOnBurialSurplus
open Catalog

def words : List String := ["ור\"מ", "מספקא", "ליה", "אי", "תפיס", "אי", "לא", "תפיס", "הלכך", "לא", "יגע", "בהן", "עד", "שיבא", "אליהו", "ור'", "נתן", "פשיטא", "ליה", "דודאי", "תפיס", "הלכך", "יעשה", "דימוס", "על", "קברו"]

abbrev outcome (certainlyCovered : Bool) : Nat := if certainlyCovered then 1 else 0
abbrev uncertainSage : Person := «rabbi-meir»
abbrev certainSage : Person := «rabbi-natan-habavli»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ור\"מ"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 16).take 1 = ["נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 9).take 6 = ["לא", "יגע", "בהן", "עד", "שיבא", "אליהו"]) ∧
    (uncertainSage = «rabbi-meir» ∧ outcome false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 22).take 4 = ["יעשה", "דימוס", "על", "קברו"]) ∧
    (certainSage = «rabbi-natan-habavli» ∧ outcome true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirAndNatanOnBurialSurplus
