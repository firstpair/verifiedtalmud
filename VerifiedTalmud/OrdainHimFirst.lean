import VerifiedTalmud.Catalog
/-! 30b:2–3. He had not yet succeeded when he sat before Rabbi Yoḥanan. Rabbi Yoḥanan asked whether the law follows Rabbi Yehoshua ben Korḥa; Rabbi Shimon ben Elyakim said this one knows, but let the master ordain him first. -/
namespace Talmud.OrdainHimFirst
open Catalog

def paragraph2 : List String := ["רבי", "שמעון", "בן", "אליקים", "הוה", "משתקיד", "עליה", "דר'", "יוסי", "ברבי", "חנינא", "למסמכיה", "ולא", "קא", "מיסתייע", "מילתא", "יומא", "חד", "הוה", "יתיב", "קמיה", "דר'", "יוחנן"]
def paragraph3 : List String := ["אמר", "להו", "מי", "איכא", "דידע", "הלכה", "כרבי", "יהושע", "בן", "קרחה", "או", "לא", "א\"ל", "רבי", "שמעון", "בן", "אליקים", "דין", "ידע", "אמר", "ליה", "לימא", "איזו", "אמר", "ליה", "ליסמכיה", "מר", "ברישא", "סמכיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev soughtOrdinationFor (p : Person) : Option Person := if p = «rabbi-shimon-b-eliyakim» then some «rabbi-yose-b-chanina» else none
abbrev ordainedBy (p : Person) : Option Person := if p = «rabbi-yose-b-chanina» then some «rabbi-yochanan-b-napacha» else none
abbrev answers (ordained knowsLaw : Bool) := ordained && knowsLaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-eliyakim» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "אליקים"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 30).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-eliyakim» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 11).take 5 = ["למסמכיה", "ולא", "קא", "מיסתייע", "מילתא"]) ∧
    (soughtOrdinationFor «rabbi-shimon-b-eliyakim» = some «rabbi-yose-b-chanina») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-eliyakim» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 48).take 4 = ["ליסמכיה", "מר", "ברישא", "סמכיה"]) ∧
    (ordainedBy «rabbi-yose-b-chanina» = some «rabbi-yochanan-b-napacha» ∧ answers false true = false ∧ answers true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrdainHimFirst
