import VerifiedTalmud.Catalog
/-! 47b:2–3. Code the handful as zero, a doubt as one and the remainder as two. Only what lies between the fingers, neither inside nor outside. The catalog writes this sage as Yehoshua of Uzza. -/
namespace Talmud.BetweenTheFingers
open Catalog

def paragraph2 : List String := ["א\"ר", "יוחנן", "בעי", "רבי", "יהושע", "בן", "עוזאה", "בין", "הבינים", "של", "מלא", "קומצו", "מהו", "א\"ר", "פפא", "דגואי", "לא", "תיבעי", "לך", "דודאי", "קומץ", "הוא", "דבראי", "לא", "תיבעי", "לך", "דודאי", "שירים", "הוא"]
def paragraph3 : List String := ["כי", "תיבעי", "לך", "דביני", "ביני", "מאי", "א\"ר", "יוחנן", "הדר", "פשטה", "יהושע", "[בן]", "עוזאה", "בין", "הבינים", "ספק", "נינהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev status (inner outer : Bool) : Nat := if inner then 0 else if outer then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "בעי"]) else
  if p = «rabbi-yehoshua-b-uzaa» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "עוזאה"]) else
  if p = «rav-pappa» then decide ((words.drop 14).take 1 = ["פפא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-uzaa» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 15).take 7 = ["דגואי", "לא", "תיבעי", "לך", "דודאי", "קומץ", "הוא"]) ∧
    (status true o = 0) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-uzaa» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 42).take 4 = ["בין", "הבינים", "ספק", "נינהו"]) ∧
    (status i o = 1 ↔ i = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.BetweenTheFingers
