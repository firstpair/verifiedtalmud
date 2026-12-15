import VerifiedTalmud.Catalog
/-! 55a:4–6. The variables are the value of the cow and of the consecrated cow. Exchanging one for the other redeems the consecrated property, and the hand of the Temple is uppermost: it receives the higher value. The first flag marks redeeming the original consecration, the second redeeming the second one. He adds a fifth for the first and not for the second. -/
namespace Talmud.HandOfTheTempleIsUppermost
open Catalog

def paragraph4 : List String := ["כדאמר", "רבא", "(ויקרא", "ו,", "ג)", "העולה", "עולה", "ראשונה", "ה\"נ", "הטמאה", "טמאה", "ראשונה"]
def paragraph5 : List String := ["תניא", "כוותיה", "דריב\"ל", "פרה", "זו", "תחת", "פרה", "של", "הקדש", "טלית", "זו", "תחת", "טלית", "של", "הקדש", "הקדשו", "פדוי", "ויד", "הקדש", "על", "העליונה"]
def paragraph6 : List String := ["פרה", "זו", "בחמש", "סלעים", "תחת", "פרה", "של", "הקדש", "טלית", "זו", "בחמש", "סלעים", "תחת", "טלית", "של", "הקדש", "הקדשו", "פדוי", "על", "הקדש", "ראשון", "מוסיף", "חומש", "על", "הקדש", "שני", "אין", "מוסיף", "חומש:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev upper (secular consecrated : Nat) : Nat := max secular consecrated
abbrev addsFifth (firstConsecration secondConsecration : Bool) : Bool := firstConsecration && !secondConsecration

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 1 = ["דריב\"ל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 27).take 6 = ["הקדשו", "פדוי", "ויד", "הקדש", "על", "העליונה"]) ∧
    (a ≤ b → upper a b = b) := by
  refine ⟨by decide, ?_⟩
  unfold upper
  omega

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 51).take 10 = ["על", "הקדש", "ראשון", "מוסיף", "חומש", "על", "הקדש", "שני", "אין", "מוסיף"]) ∧
    (addsFifth true false = true ∧ addsFifth f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HandOfTheTempleIsUppermost
