import VerifiedTalmud.Catalog
/-! 66b:10–11. The first flag marks Rabbi Yose’s view, the second the instruction to give. Even the great court in Jerusalem should learn to write it and give it. The first flag marks the reading of signatures, the second a new court. Yes, a new court may not yet know how to sign, so that reading is not ruled out. -/
namespace Talmud.WriteMeansWritingTheGet
open Catalog

def paragraph10 : List String := ["היא", "גופא", "קא", "מיבעיא", "ליה", "כתובו", "כתב", "ידן", "הוא", "או", "כתב", "הגט", "הוא", "פשיטא", "דכתב", "הגט", "הוא", "דקתני", "סיפא", "אמר", "רבי", "יוסי", "נומינו", "לשליח", "אף", "אנו", "מקובלין", "שאפי'", "אמר", "לב\"ד", "הגדול", "שבירושלים", "תנו", "גט", "לאשתי", "שילמדו", "ויכתבו", "ויתנו", "לה"]
def paragraph11 : List String := ["אי", "אמרת", "בשלמא", "כתב", "הגט", "הוא", "שפיר", "אלא", "אי", "אמרת", "כתב", "ידן", "הוא", "מי", "איכא", "בי", "דינא", "דלא", "ידעי", "מחתם", "חתימת", "ידייהו", "אין", "איכא", "בי", "דינא", "חדתא"]

def words : List String := paragraph10 ++ paragraph11
abbrev courtWrites (yoseView toldGive : Bool) : Bool := yoseView && toldGive
abbrev meaningSure (ownSignatures newCourt : Bool) : Bool := !ownSignatures || !newCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 3 = ["אמר", "רבי", "יוסי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 4 = ["שילמדו", "ויכתבו", "ויתנו", "לה"]) ∧
    (courtWrites true true = true ∧ courtWrites false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 61).take 5 = ["אין", "איכא", "בי", "דינא", "חדתא"]) ∧
    (meaningSure true true = false ∧ meaningSure false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WriteMeansWritingTheGet
