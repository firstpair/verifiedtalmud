import VerifiedTalmud.Catalog
/-! 38b:6. A true value denotes the blessing for produce of the ground, which Rav Naḥman reports in the name of Shmuel. Ulla reports the general blessing in the name of Rabbi Yoḥanan. -/
namespace Talmud.CookedVegetablesBlessing
open Catalog

def words : List String := ["דרש", "רב", "נחמן", "משום", "רבינו", "ומנו", "שמואל", "שלקות", "מברכין", "עליהם", "בפה\"א", "וחברינו", "היורדים", "מארץ", "ישראל", "ומנו", "עולא", "משמיה", "דר'", "יוחנן", "אמר", "שלקות", "מברכין", "עליהן", "שהכל", "נהיה", "בדברו"]

abbrev groundBlessing (p : Person) : Bool := decide (p = «shmuel-(amora)»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «ulla» then decide ((words.drop 16).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 2 = ["ומנו", "שמואל"]) ∧
    (groundBlessing «shmuel-(amora)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["שלקות", "מברכין", "עליהן", "שהכל", "נהיה", "בדברו"]) ∧
    (groundBlessing «rabbi-yochanan-b-napacha» = false ∧ groundBlessing «shmuel-(amora)» ≠ groundBlessing «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CookedVegetablesBlessing
