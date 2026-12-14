import VerifiedTalmud.Catalog
/-! 40a:5. Treat each of the three grounds as contributing at most one. The question raised by Rav Naḥman would eliminate one of the three. With the contested ground absent, both independent grounds must hold to reach two. This checks the objection without assuming its conclusion. -/
namespace Talmud.NahmanThreeLiabilities
open Catalog

def words : List String := ["איתיביה", "רב", "נחמן", "לרב", "הונא", "השוחט", "חטאת", "בשבת", "בחוץ", "לעבודת", "כוכבים", "חייב", "שלש", "חטאות", "ואי", "אמרת", "כיון", "ששחט", "בה", "סימן", "אחד", "אסרה", "אשחוטי", "חוץ", "לא", "ליחייב"]

def count (a b c : Bool) := a.toNat + b.toNat + c.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 1 = ["הונא"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 11).take 3 = ["חייב", "שלש", "חטאות"] ∧
     (words.drop 22).take 4 = ["אשחוטי", "חוץ", "לא", "ליחייב"]) ∧
    (count a b c = 3 ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["איתיביה", "רב", "נחמן", "לרב", "הונא"] ∧
     (words.drop 11).take 3 = ["חייב", "שלש", "חטאות"]) ∧
    (count a b false = 2 ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NahmanThreeLiabilities
