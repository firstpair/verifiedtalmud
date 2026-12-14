import VerifiedTalmud.Catalog
/-! 18b:8–9. The flags mark a Festival and that the vessel is full of water. Shmuel explains that the vessel is not immersed with its water to purify it on a Festival. The flags mark a fast day and the obligation. All who are obligated immerse as usual, both on the Ninth of Av and on Yom Kippur. -/
namespace Talmud.ImmersingAVesselInItsWater
open Catalog

def paragraph8 : List String := ["וממאי", "דמההיא", "הדר", "ביה", "דלמא", "מהא", "הדר", "ביה", "לא", "סלקא", "דעתך", "דתניא", "כל", "חייבי", "טבילות", "טובלין", "כדרכן", "בין", "בתשעה", "באב", "בין", "ביוה\"כ:"]
def paragraph9 : List String := ["ושוין", "שמשיקין", "את", "המים", "בכלי", "אבן", "וכו':", "מאי", "אבל", "לא", "מטבילין", "אמר", "שמואל", "אין", "מטבילין", "את", "הכלי", "על", "גב", "מימיו", "לטהרו", "ביום", "טוב"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayImmerse (festival waterInside : Bool) : Bool := !(festival && waterInside)
abbrev ownImmersion (fastDay : Bool) (obligated : Bool) : Bool := obligated || !fastDay

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 3 = ["אמר", "שמואל", "אין"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 35).take 10 = ["אין", "מטבילין", "את", "הכלי", "על", "גב", "מימיו", "לטהרו", "ביום", "טוב"]) ∧
    (mayImmerse true true = false ∧ mayImmerse false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 8 = ["כל", "חייבי", "טבילות", "טובלין", "כדרכן", "בין", "בתשעה", "באב"]) ∧
    (ownImmersion f true = true ∧ ownImmersion false o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.ImmersingAVesselInItsWater
