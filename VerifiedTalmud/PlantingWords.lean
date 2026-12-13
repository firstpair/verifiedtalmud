import VerifiedTalmud.Catalog
/-! 84b:5. EXEGESIS Use the numerical readings of four words in Rav Yehuda’s exposition. -/
namespace Talmud.PlantingWords
open Catalog

def words : List String := ["גמ׳", "מאי", "משמע", "אמר", "רב", "יהודה", "כי", "כארץ", "תוציא", "צמחה", "תוציא", "חד", "צמחה", "חד", "הרי", "תרי", "זרועיה", "תרי", "הא", "ארבע", "תצמיח", "חד", "הא", "חמשה"]

def valueOf (w : String) : Nat := if w = "חד" then 1 else if w = "תרי" then 2 else 0
def terms := [11,13,17,21].map (fun i => valueOf (words[i]?.getD ""))
def reading (p : Person) := p = «rav-yehudah-b-yechezkel» ∧ words[5]? = some "יהודה" ∧ words[16]? = some "זרועיה"

theorem partialSums : reading «rav-yehudah-b-yechezkel» ∧ (terms.take 2).sum = 2 ∧ (terms.take 3).sum = 4 ∧
    terms.sum = 5 := by unfold reading; decide

theorem plural (n : Nat) (_h : reading «rav-yehudah-b-yechezkel») :
    terms[0]?.getD 0 + terms[1]?.getD 0 + n + terms[3]?.getD 0 = 5 ↔ n = 2 := by
  have e : terms = [1,1,2,1] := by decide
  rw [e]; simp; omega

end Talmud.PlantingWords
