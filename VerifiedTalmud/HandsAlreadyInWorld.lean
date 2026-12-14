import VerifiedTalmud.Catalog
/-! 85b:5–6. The flags mark one’s own produce and a prohibition laid on oneself. Only another’s produce forbidden to another fails both. A true flag marks something already in existence. The hands exist though their future work does not. -/
namespace Talmud.HandsAlreadyInWorld
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "אביי", "בשלמא", "אדם", "אוסר", "פירות", "חבירו", "עליו", "שהרי", "אדם", "אוסר", "פירותיו", "על", "חבירו", "אלא", "יאסור", "דבר", "שלא", "בא", "לעולם", "על", "חבירו", "שהרי", "אין", "אדם", "אוסר", "פירות", "חבירו", "על", "חבירו"]
def paragraph6 : List String := ["אלא", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "באומרת", "יקדשו", "ידי", "לעושיהן", "דידים", "הא", "איתנהו", "בעולם"]

def words : List String := paragraph5 ++ paragraph6
abbrev canForbid (ownProduce onSelf : Bool) := ownProduce || onSelf
abbrev effective (present : Bool) := present

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 34).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 4).take 11 = ["אדם", "אוסר", "פירות", "חבירו", "עליו", "שהרי", "אדם", "אוסר", "פירותיו", "על", "חבירו"]) ∧
    (canForbid o s = false ↔ o = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 38).take 8 = ["באומרת", "יקדשו", "ידי", "לעושיהן", "דידים", "הא", "איתנהו", "בעולם"]) ∧
    (effective p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HandsAlreadyInWorld
