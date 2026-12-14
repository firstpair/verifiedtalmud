import VerifiedTalmud.Catalog
/-! 59a:11–12. The first flag marks his own produce, the second a prohibition on himself. Only another’s produce forbidden to another is beyond his power. The first flag records that the object exists now, the second that it was consecrated. Hands exist; future earnings do not. -/
namespace Talmud.ProhibitingAnothersProduce
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "אביי", "בשלמא", "אדם", "אוסר", "פירות", "חבירו", "עליו", "שכן", "אדם", "אוסר", "פירותיו", "על", "חבירו", "יאסר", "דבר", "שלא", "בא", "לעולם", "על", "חבירו", "שכן", "אין", "אדם", "אוסר", "פירות", "חבירו", "על", "חבירו"]
def paragraph12 : List String := ["אלא", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "באומרת", "יקדשו", "ידי", "לעושיהם", "דידים", "איתנהו", "בעולם"]

def words : List String := paragraph11 ++ paragraph12
abbrev canProhibit (ownProduce onHimself : Bool) := ownProduce || onHimself
abbrev takesEffect (existsNow consecrated : Bool) := existsNow && consecrated

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["ליה", "אביי", "בשלמא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 32).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 22).take 8 = ["שכן", "אין", "אדם", "אוסר", "פירות", "חבירו", "על", "חבירו"]) ∧
    (canProhibit o s = false ↔ (o = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 38).take 6 = ["יקדשו", "ידי", "לעושיהם", "דידים", "איתנהו", "בעולם"]) ∧
    (takesEffect true true = true ∧ takesEffect false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProhibitingAnothersProduce
