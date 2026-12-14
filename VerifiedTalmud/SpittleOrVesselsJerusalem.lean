import VerifiedTalmud.Catalog
/-! 19b:6. A flag is true when that sage is the one who spoke of spittle. The paragraph does not say who said which. Both assignments fit the wording. The objection that each rule was already taught applies either way. -/
namespace Talmud.SpittleOrVesselsJerusalem
open Catalog

def words : List String := ["גופא", "ר'", "אלעזר", "ור'", "יוסי", "בר'", "חנינא", "חד", "אמר", "לא", "גזרו", "על", "ספק", "הרוקין", "שבירושלים", "וחד", "אמר", "לא", "גזרו", "על", "ספק", "הכלים", "שבירושלים", "רוקין", "תנינא", "כלים", "תנינא"]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 16 = ["חד", "אמר", "לא", "גזרו", "על", "ספק", "הרוקין", "שבירושלים", "וחד", "אמר", "לא", "גזרו", "על", "ספק", "הכלים", "שבירושלים"]) ∧
    (fits a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 23).take 4 = ["רוקין", "תנינא", "כלים", "תנינא"]) ∧
    (fits a b = true → fits b a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SpittleOrVesselsJerusalem
