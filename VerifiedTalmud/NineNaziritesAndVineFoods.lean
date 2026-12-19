import VerifiedTalmud.Catalog
/-! 34a:6, 34a:10. Distinguish nine people extending the chain from one undertaking all nine terms. Model Rav Sheshet’s answer by assigning one term for each of the nine prior declarations to the final speaker. Take two vine products in common units and a positive olive bulk as the threshold. A portion below that mark needs exactly the shortfall or more in the other. -/
namespace Talmud.NineNaziritesAndVineFoods
open Catalog

def paragraph6 : List String := ["גמ׳", "תני", "חדא", "תשעה", "נזירים", "ותניא", "אידך", "תשע", "נזיריות", "בשלמא", "תשעה", "נזירין", "כגון", "דהוי", "גברי", "טפי", "דאיתפיס", "ואזיל", "ביה"]
def paragraph10 : List String := ["מתני׳", "שלשה", "מינין", "אסורין", "בנזיר", "הטומאה", "והתגלחת", "והיוצא", "מן", "הגפן", "וכל", "היוצא", "מן", "הגפן", "מצטרפין", "זה", "עם", "זה", "ואין", "חייב", "עד", "שיאכל", "מן", "הענבים", "כזית"]

def words : List String := paragraph6 ++ paragraph10
def context34ap8 : List String := ["אבל", "תלת", "היכי", "משכחת", "לה", "אמר", "רב", "ששת", "כגון", "דאמר", "הריני", "נזיר", "ונזירות", "הכל", "עלי:"]
def total (persons : Nat) (allTerms : Bool) := if allTerms then persons else 1
def combines (a b measure : Nat) := decide (measure ≤ a+b)
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context34ap8.drop 5).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem peopleOrTerms  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 6 = ["תשעה", "נזירים", "ותניא", "אידך", "תשע", "נזיריות"]) ∧
    (((context34ap8.drop 10).take 5 = ["הריני", "נזיר", "ונזירות", "הכל", "עלי:"]) ∧ (total 9 true = 9 ∧ total 9 false = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem aggregate (a b m : Nat) :
    ((words.drop 29).take 8 = ["וכל", "היוצא", "מן", "הגפן", "מצטרפין", "זה", "עם", "זה"]) ∧
    (a < m → (combines a b m = true ↔ m-a ≤ b)) := by
  refine ⟨by decide, ?_⟩
  simp [combines]
  omega

end Talmud.NineNaziritesAndVineFoods
