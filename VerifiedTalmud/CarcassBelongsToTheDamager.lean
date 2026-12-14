import VerifiedTalmud.Catalog
/-! 10b:25. The first flag marks that the verse is written, the second Ḥizkiya’s reading as explained by Abaye. With the verse the carcass belongs to the injured party. The questioner, Rav Kahana, is not linked until the catalog separates the Sages of that name. Without it one would say that the carcass belongs to the one who caused the damage. -/
namespace Talmud.CarcassBelongsToTheDamager
open Catalog

def words : List String := ["א\"ל", "רב", "כהנא", "לרב", "אלא", "טעמא", "דכתב", "רחמנא", "והמת", "יהיה", "לו", "הא", "לאו", "הכי", "הוה", "אמינא", "נבילה", "דמזיק", "הויא"]

abbrev carcassToDamager (verseWritten hizkiyaReading : Bool) := !verseWritten && hizkiyaReading

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["לרב", "אלא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["דכתב", "רחמנא", "והמת", "יהיה", "לו"]) ∧
    (carcassToDamager true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 16).take 3 = ["נבילה", "דמזיק", "הויא"]) ∧
    (carcassToDamager false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassBelongsToTheDamager
