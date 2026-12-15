import VerifiedTalmud.Catalog
/-! 51a:9–11. Assume a related expression is available. The distinction concerns whether an exact counterpart is also present. Formalize priority between classes, without choosing among candidates in the same class. -/
namespace Talmud.PriorityOfAnExactVerbalAnalogy
open Catalog

def paragraph9 : List String := ["ונילף", "(במדבר", "לה,", "ד)", "מקיר", "העיר", "וחוצה", "אלף", "אמה", "דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מחוצה"]
def paragraph10 : List String := ["ומאי", "נפקא", "מינה", "הא", "תנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "(ויקרא", "יד,", "מד)", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"]
def paragraph11 : List String := ["הני", "מילי", "היכא", "דליכא", "מידי", "דדמי", "ליה", "אבל", "היכא", "דאיכא", "מידי", "דדמי", "ליה", "מדמי", "ליה", "ילפינן:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive MatchKind where | exactForm | related deriving DecidableEq
abbrev eligible (exactAvailable : Bool) (kind : MatchKind) := match kind with | .exactForm => exactAvailable | .related => !exactAvailable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 22).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 7 = ["דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מחוצה"] ∧
     (words.drop 34).take 6 = ["זו", "היא", "שיבה", "זו", "היא", "ביאה"]) ∧
    (eligible e .related = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) (x y : MatchKind) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 40).take 7 = ["הני", "מילי", "היכא", "דליכא", "מידי", "דדמי", "ליה"] ∧
     (words.drop 47).take 9 = ["אבל", "היכא", "דאיכא", "מידי", "דדמי", "ליה", "מדמי", "ליה", "ילפינן:"]) ∧
    (eligible e x = true → eligible e y = true → x = y) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases x <;> cases y <;> decide

end Talmud.PriorityOfAnExactVerbalAnalogy
