import VerifiedTalmud.Catalog
/-! 3b:19–20. A true flag means the difficulty raised by Rav Aḥa son of Rava still stands. Each flag records whether the offering is valid for that sage. Rabba is taken as Rabba bar Naḥmani. -/
namespace Talmud.OpenQuestionOfRavHoshaya
open Catalog

def paragraph19 : List String := ["כרב", "אשי", "לא", "אמרי", "משום", "קושיא", "דרב", "אחא", "בריה", "דרבא"]
def paragraph20 : List String := ["מילתא", "דפשיטא", "ליה", "לרבה", "להאי", "גיסא", "ולרבא", "להאי", "גיסא", "מיבעיא", "ליה", "לרב", "הושעיא", "דבעי", "רב", "הושעיא", "ואמרי", "לה", "בעא", "מיניה", "רב", "הושעיא", "מרבי", "אסי", "מנחה", "לשום", "זבח"]

def words : List String := paragraph19 ++ paragraph20
abbrev adopted (objectionStands : Bool) := !objectionStands
abbrev disputed (rabbaValid ravaValid : Bool) := rabbaValid != ravaValid

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["כרב", "אשי"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 7).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 24).take 2 = ["רב", "הושעיא"]) else
  if p = «rabbi-assi» then decide ((words.drop 32).take 2 = ["מרבי", "אסי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 13).take 1 = ["לרבה"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["ולרבא"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["כרב", "אשי", "לא", "אמרי", "משום", "קושיא", "דרב", "אחא", "בריה", "דרבא"]) ∧
    (adopted q = false ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 9 = ["מילתא", "דפשיטא", "ליה", "לרבה", "להאי", "גיסא", "ולרבא", "להאי", "גיסא"]) ∧
    (disputed a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OpenQuestionOfRavHoshaya
