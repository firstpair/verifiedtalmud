import VerifiedTalmud.Catalog
/-! 42b:10–12. He neither performs ḥalitza nor levirate marriage; the second flag marks Rabbi Akiva’s view. כר"ע is Rabbi Akiva. It says “since he changed, he changed”: once opened he may be a congenital eunuch; the second flag marks that reasoning, which the other baraita rejects. -/
namespace Talmud.ChangedOnceChangedAlways
open Catalog

def paragraph10 : List String := ["סברוה", "דכ\"ע", "כר\"ע", "דאמר", "סריס", "חמה", "לא", "חולץ", "ולא", "מייבם"]
def paragraph11 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמ\"ד", "חולץ", "וחולצין", "לאשתו", "ומיבמים", "את", "אשתו", "לא", "אמרינן", "הואיל", "ואישתני", "אישתני"]
def paragraph12 : List String := ["ומ\"ד", "חולצת", "ולא", "מתייבמת", "אמרינן", "הואיל", "ואישתני", "אישתני"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev performs (sarisChamma akivaView : Bool) : Bool := !(sarisChamma && akivaView)
abbrev mayYibum (tumtum sinceChanged : Bool) : Bool := !(tumtum && sinceChanged)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["כר\"ע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 6 = ["סריס", "חמה", "לא", "חולץ", "ולא", "מייבם"]) ∧
    (performs true true = false ∧ performs false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 4 = ["אמרינן", "הואיל", "ואישתני", "אישתני"]) ∧
    (mayYibum true true = false ∧ mayYibum true false = true ∧ mayYibum false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChangedOnceChangedAlways
