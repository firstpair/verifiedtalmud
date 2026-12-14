import VerifiedTalmud.Catalog
/-! 93b:13–14. Rabbi Yirmeya’s dilemma is resolved from a baraita: nothing may interpose between the man and the offering. The flags mark placing on the head and an interposition. From the verse about Aaron, “his hand” and “two” build the principle that every “his hand” means two. -/
namespace Talmud.ClothBetweenHandAndOffering
open Catalog

def paragraph13 : List String := ["בעי", "רבי", "ירמיה", "מטלית", "מהו", "שתחוץ", "תא", "שמע", "ובלבד", "שלא", "תהא", "דבר", "חוצץ", "בינו", "לבין", "הזבח:"]
def paragraph14 : List String := ["ובשתי", "ידים:", "מנא", "הני", "מילי", "אמר", "ריש", "לקיש", "דאמר", "קרא", "(ויקרא", "טז,", "כא)", "וסמך", "אהרן", "את", "שתי", "ידו", "כתיב", "ידו", "וכתיב", "שתי", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "ידו", "הרי", "כאן", "שתים", "עד", "שיפרט", "לך", "הכתוב", "אחת"]

def words : List String := paragraph13 ++ paragraph14
abbrev validPlacing (hands : Nat) (onHead interposed : Bool) : Bool := hands == 2 && onHead && !interposed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 6 = ["ובלבד", "שלא", "תהא", "דבר", "חוצץ", "בינו"]) ∧
    (validPlacing 2 true true = false ∧ validPlacing 2 true false = true ∧ validPlacing 2 false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 7 = ["כל", "מקום", "שנאמר", "ידו", "הרי", "כאן", "שתים"]) ∧
    (validPlacing 1 true false = false ∧ validPlacing 2 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClothBetweenHandAndOffering
