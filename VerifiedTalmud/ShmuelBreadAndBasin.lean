import VerifiedTalmud.Catalog
/-! 143a:12–13. Restrict the comparison to Shmuel’s bread and Rabba’s basin of water. Availability means the named accompaniment is present. The separate practice of Rav Huna son of Rav Yehoshua is outside this two-method comparison. -/
namespace Talmud.ShmuelBreadAndBasin
open Catalog

def paragraph12 : List String := ["שמואל", "מטלטל", "להו", "אגב", "ריפתא:", "(שרנ\"ם", "שפ\"ז", "סימן):", "שמואל", "לטעמיה", "דאמר", "שמואל", "עושה", "אדם", "כל", "צרכו", "בפת"]
def paragraph13 : List String := ["רבה", "מטלטל", "להו", "אגב", "לקנא", "דמיא", "רב", "הונא", "בריה", "דרב", "יהושע", "עביד", "להו", "כגרף", "של", "ריעי", "א\"ל", "רב", "אשי", "לאמימר", "וכי", "עושין", "גרף", "של", "ריעי", "לכתחילה"]

def words : List String := paragraph12 ++ paragraph13
abbrev recordedMeans (p : Person) (bread basin : Bool) : Prop := (p = «shmuel-(amora)» ∧ bread = true) ∨ (p = «rabbah-b-nachmani» ∧ basin = true)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 17).take 1 = ["רבה"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 24).take 1 = ["הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 1 = ["אשי"]) else
  if p = «amemar» then decide ((words.drop 36).take 1 = ["לאמימר"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 0).take 5 = ["שמואל", "מטלטל", "להו", "אגב", "ריפתא:"] ∧
     (words.drop 17).take 6 = ["רבה", "מטלטל", "להו", "אגב", "לקנא", "דמיא"]) ∧
    (recordedMeans «shmuel-(amora)» b w ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  simp [recordedMeans, show «shmuel-(amora)» ≠ «rabbah-b-nachmani» by decide]

theorem consequence (b w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 17).take 6 = ["רבה", "מטלטל", "להו", "אגב", "לקנא", "דמיא"] ∧
     (words.drop 23).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) ∧
    ((recordedMeans «shmuel-(amora)» b w ∧ recordedMeans «rabbah-b-nachmani» b w) ↔ b = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  simp [recordedMeans, show «shmuel-(amora)» ≠ «rabbah-b-nachmani» by decide, show «rabbah-b-nachmani» ≠ «shmuel-(amora)» by decide]

end Talmud.ShmuelBreadAndBasin
