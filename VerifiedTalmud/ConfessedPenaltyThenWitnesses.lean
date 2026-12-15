import VerifiedTalmud.Catalog
/-! 75a:7–8. One who admits a penalty and then witnesses come is exempt from the double payment; the flags mark the prior admission and the witnesses. To teach that the thief himself pays double, as the school of Ḥizkiya taught, not only a bailee who claims theft. Ḥizkiya is taken as the catalog’s Rabbi Ḥizkiyah. -/
namespace Talmud.ConfessedPenaltyThenWitnesses
open Catalog

def paragraph7 : List String := ["למה", "לי", "(שמות", "כב,", "ח)", "מאשר", "ירשיעון", "נפקא", "אלא", "ש\"מ", "מודה", "בקנס", "ואח\"כ", "באו", "עדים", "פטור"]
def paragraph8 : List String := ["ושמואל", "אמר", "לך", "ההוא", "מבעי", "ליה", "לגנב", "עצמו", "כדתנא", "דבי", "חזקיה"]

def words : List String := paragraph7 ++ paragraph8
abbrev paysDouble (confessedFirst witnesses : Bool) : Bool := witnesses && !confessedFirst
abbrev doubleApplies (thief bailee : Bool) : Bool := thief || bailee

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["ושמואל"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 25).take 2 = ["דבי", "חזקיה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 5).take 3 = ["מאשר", "ירשיעון", "נפקא"]) ∧
    (paysDouble true w = false ∧ paysDouble false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 19).take 5 = ["ההוא", "מבעי", "ליה", "לגנב", "עצמו"]) ∧
    (doubleApplies true b = true ∧ doubleApplies false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ConfessedPenaltyThenWitnesses
