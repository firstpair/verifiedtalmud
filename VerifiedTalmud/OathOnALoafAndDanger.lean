import VerifiedTalmud.Catalog
/-! 26b:6–8. The first flag marks danger to life, the second the oath. If his life is in danger the Master should permit him to eat. The first flag marks one who would have refrained had he known, the second an unwitting act. Only one who would have refrained brings an offering. -/
namespace Talmud.OathOnALoafAndDanger
open Catalog

def paragraph6 : List String := ["בעא", "מיניה", "רבינא", "מרבא", "נשבע", "על", "ככר", "ומסתכן", "עליה", "מהו"]
def paragraph7 : List String := ["מסתכן", "לישרי", "ליה", "מר", "אלא", "מצטער", "ואכלה", "בשגגת", "שבועה", "מאי"]
def paragraph8 : List String := ["א\"ל", "תנינא", "שב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו", "לא", "שב", "מידיעתו", "אין", "מביא", "קרבן", "על", "שגגתו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev permitted (danger sworn : Bool) : Bool := danger || !sworn
abbrev bringsOffering (wouldRefrain unwitting : Bool) : Bool := wouldRefrain && unwitting

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["מרבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["מסתכן", "לישרי", "ליה", "מר"]) ∧
    (permitted true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["שב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו"]) ∧
    (bringsOffering false u = false ∧ bringsOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.OathOnALoafAndDanger
