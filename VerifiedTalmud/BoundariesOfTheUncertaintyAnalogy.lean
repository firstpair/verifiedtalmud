import VerifiedTalmud.Catalog
/-! 28b:1. Fix a source that transmits impurity upon contact. The proposed extension in an uncertain case is precisely the result otherwise reached with definite contact. Its eventual scope is a separate parameter. Read the next two analogies back into the conclusion. With uncertain contact the private setting and ability to answer are independently necessary. Counting either one as sufficient changes exactly the mixed cases. -/
namespace Talmud.BoundariesOfTheUncertaintyAnalogy
open Catalog

def words : List String := ["כודאי"]
def context28ap22 : List String := ["מכאן", "אתה", "דן", "לשרץ", "ומה", "סוטה", "שלא", "עשה", "בה", "שוגג", "כמזיד", "ואונס", "כרצון", "עשה", "בה", "ספק", "כודאי", "שרץ", "שעשה", "בו", "שוגג", "כמזיד", "ואונס", "כרצון", "אינו", "דין", "שיעשה", "בו", "ספק"]
def context28bp2 : List String := ["וממקום", "שבאת", "מה", "סוטה", "רשות", "היחיד", "אף", "שרץ", "רשות", "היחיד"]
def context28bp3 : List String := ["ומה", "סוטה", "דבר", "שיש", "בו", "דעת", "לישאל", "אף", "שרץ", "דבר", "שיש", "בו", "דעת", "לישאל"]
def context28bp4 : List String := ["ומכאן", "אמרו", "דבר", "שיש", "בו", "דעת", "לישאל", "ברשות", "היחיד", "ספיקו", "טמא", "ברה\"ר", "ספיקו", "טהור", "ושאין", "בו", "דעת", "לישאל", "בין", "ברה\"י", "בין", "ברה\"ר", "ספיקו", "טהור"]


def classified (certain enclosed canAnswer : Bool) :=
  certain || (enclosed && canAnswer)

theorem amplification (p a : Bool) :
    ((context28ap22.drop 0).take 4 = ["מכאן", "אתה", "דן", "לשרץ"] ∧
     (context28ap22.drop 13).take 4 = ["עשה", "בה", "ספק", "כודאי"] ∧
     (words.drop 0).take 1 = ["כודאי"]) ∧
    (classified false p a = classified true p a ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem twoRestrictions (p a : Bool) :
    ((context28bp2.drop 2).take 8 = ["מה", "סוטה", "רשות", "היחיד", "אף", "שרץ", "רשות", "היחיד"] ∧
     (context28bp3.drop 7).take 7 = ["אף", "שרץ", "דבר", "שיש", "בו", "דעת", "לישאל"] ∧
     (context28bp4.drop 9).take 5 = ["ספיקו", "טמא", "ברה\"ר", "ספיקו", "טהור"] ∧
     (words.drop 0).take 1 = ["כודאי"]) ∧
    (classified false p a ≠ (p || a) ↔ p ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.BoundariesOfTheUncertaintyAnalogy
