import VerifiedTalmud.Catalog
/-! 60b:10–11. The first flag says the stain was found on something susceptible to impurity, the second that Rabbi Neḥemya’s rule is followed. In the incident the Sages declared the women impure even for the olive leaf. Rabbi Yaakov declares the stain impure and Rabbi Neḥemya pure; the Sages ruled like Rabbi Neḥemya, so a stain on an insusceptible object is pure while one on a susceptible object stays impure. Rabbi Yaakov is not linked because several catalog persons bear the name. -/
namespace Talmud.BloodOnAnOliveLeaf
open Catalog

def paragraph10 : List String := ["היה", "מעשה", "ונמצא", "דם", "על", "שפתה", "של", "אמבטי", "ועל", "עלה", "של", "זית", "בשעה", "שמסיקות", "את", "התנור", "ובא", "מעשה", "לפני", "חכמים", "וטמאום"]
def paragraph11 : List String := ["תנאי", "היא", "דתניא", "ר'", "יעקב", "מטמא", "ורבי", "נחמיה", "מטהר", "והורו", "חכמים", "כרבי", "נחמיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev stainImpure (susceptible nehemyaRule : Bool) : Bool := susceptible || !nehemyaRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 27).take 2 = ["ורבי", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 16).take 5 = ["ובא", "מעשה", "לפני", "חכמים", "וטמאום"]) ∧
    (stainImpure false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 30).take 4 = ["והורו", "חכמים", "כרבי", "נחמיה"]) ∧
    (stainImpure false true = false ∧ stainImpure true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BloodOnAnOliveLeaf
