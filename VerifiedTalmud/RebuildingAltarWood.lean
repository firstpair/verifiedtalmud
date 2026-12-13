import VerifiedTalmud.Catalog
/-! 27b:2. Remedy in the local discussion of Rabbi Yohanan’s ruling, assuming the arrangement is otherwise correct. -/
namespace Talmud.RebuildingAltarWood
open Catalog

def words : List String := ["א\"ר", "אסי", "אמר", "רבי", "יוחנן", "זר", "שסידר", "את", "המערכה", "חייב", "כיצד", "הוא", "עושה", "פורקה", "וחוזר", "וסודרה", "מאי", "אהני", "ליה", "אלא", "פורקה", "זר", "וסודרה", "כהן"]

def named (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  false
def rectified (dismantled byPriest : Bool) := dismantled && byPriest

theorem worker (d : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 13).take 3 = ["פורקה", "וחוזר", "וסודרה"] ∧
    (words.drop 16).take 3 = ["מאי", "אהני", "ליה"] ∧
    (rectified d true ≠ rectified d false ↔ d = true) := by
  cases d <;> decide

theorem roles (d p : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 20).take 4 = ["פורקה", "זר", "וסודרה", "כהן"] ∧
    (rectified d p = true ↔ d = true ∧ p = true) := by
  cases d <;> cases p <;> decide

end Talmud.RebuildingAltarWood
