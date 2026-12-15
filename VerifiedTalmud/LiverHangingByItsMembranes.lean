import VerifiedTalmud.Catalog
/-! 46a:10–11. The first flag marks a flattened olive-bulk, the second the verdict “let it stand”. The dilemmas of Rabbi Yirmeya and Rav Ashi remain unresolved. The first flag marks a liver still attached by its membranes, the second that the place that matters remains. Whichever place is required, it is there, so the animal is kosher. -/
namespace Talmud.LiverHangingByItsMembranes
open Catalog

def paragraph10 : List String := ["בעי", "ר'", "ירמיה", "מתלקט", "מהו", "כרצועה", "מהו", "בעי", "רב", "אשי", "כזית", "מרודד", "מהו", "תיקו"]
def paragraph11 : List String := ["בעא", "מיניה", "ר'", "זריקא", "מר'", "אמי", "נדלדלה", "כבד", "ומעורה", "בטרפשיה", "מהו", "אמר", "ליה", "דלדול", "זה", "איני", "יודע", "מהו", "אי", "למ\"ד", "במקום", "מרה", "הא", "איכא", "אי", "למ\"ד", "במקום", "שהיא", "חיה", "הא", "איכא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev resolved (spreadPiece teiku : Bool) : Bool := spreadPiece && !teiku
abbrev kosherDetached (attached siteIntact : Bool) : Bool := attached && siteIntact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-zerika» then decide ((words.drop 17).take 1 = ["זריקא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 19).take 1 = ["אמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 6 = ["בעי", "רב", "אשי", "כזית", "מרודד", "מהו"]) ∧
    (resolved s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 27).take 5 = ["דלדול", "זה", "איני", "יודע", "מהו"]) ∧
    (kosherDetached true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LiverHangingByItsMembranes
