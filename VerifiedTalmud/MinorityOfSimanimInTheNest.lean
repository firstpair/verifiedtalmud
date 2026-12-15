import VerifiedTalmud.Catalog
/-! 140b:3–4. The flags mark that a minority of the simanim was cut and that he can finish the slaughter. Left as they are, the fledglings would become tereifot; this side of the unresolved dilemma is modeled. Same flags. Since he can complete the slaughter, “take for yourself” applies and he would be obligated to send the mother away. The dilemma stands (teiku). -/
namespace Talmud.MinorityOfSimanimInTheNest
open Catalog

def paragraph3 : List String := ["בעי", "רב", "הושעיא", "הושיט", "ידו", "לקן", "ושחט", "מיעוט", "סימנים", "מהו"]
def paragraph4 : List String := ["מי", "אמרינן", "כיון", "דאילו", "שביק", "להו", "מטרפי", "בעינן", "לך", "ולא", "לכלביך", "או", "דלמא", "כיון", "דבידו", "למגמר", "שחיטה", "תקח", "לך", "קרינא", "ביה", "וחייב", "בשילוח", "תיקו"]

def words : List String := paragraph3 ++ paragraph4
abbrev forTheDogs (minorityCut finishes : Bool) : Bool := minorityCut && !finishes

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 0).take 3 = ["בעי", "רב", "הושעיא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 3).take 6 = ["הושיט", "ידו", "לקן", "ושחט", "מיעוט", "סימנים"]) ∧
    (forTheDogs true false = true ∧ forTheDogs false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 23).take 8 = ["כיון", "דבידו", "למגמר", "שחיטה", "תקח", "לך", "קרינא", "ביה"]) ∧
    (forTheDogs m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MinorityOfSimanimInTheNest
