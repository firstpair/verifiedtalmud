import VerifiedTalmud.Catalog
/-! 35b:4. Treat permission to eat and proprietary status as two separate tests. Impure teruma fails the first regardless of the second. Compare the combined test with a property test alone. For pure teruma distinguish the alternative concerns about susceptibility to impurity and loss. Rabbi Ami and Rabbi Asi are named without assigning either reason to one speaker. -/
namespace Talmud.FitForEatingYetNotInitiallyChosen
open Catalog

def words : List String := ["של", "תרומה", "טמאה", "פסולה:", "דלית", "בה", "היתר", "אכילה:"]
def context35bp5 : List String := ["ושל", "תרומה", "טהורה", "לא", "יטול:", "פליגי", "בה", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "מפני", "שמכשירה", "וחד", "אמר", "מפני", "שמפסידה"]
def context35bp7 : List String := ["ואם", "נטל", "כשרה", "למ\"ד", "מפני", "שאין", "בה", "היתר", "אכילה", "הרי", "יש", "בה", "היתר", "אכילה", "למ\"ד", "לפי", "שאין", "בה", "דין", "ממון", "הרי", "יש", "בה", "דין", "ממון:"]


def fit (edible property : Bool) := edible && property
def choose (edible property objection : Bool) := fit edible property && !objection

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context35bp5.drop 8).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((context35bp5.drop 10).take 1 = ["אסי"]) else
  false

theorem impureTeruma (p : Bool) :
    ((context35bp7.drop 9).take 5 = ["הרי", "יש", "בה", "היתר", "אכילה"] ∧
     (words.drop 0).take 4 = ["של", "תרומה", "טמאה", "פסולה:"] ∧
     (words.drop 4).take 4 = ["דלית", "בה", "היתר", "אכילה:"]) ∧
    (fit false p = false ∧ (fit false p ≠ p ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem otherReasons (concern : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (context35bp5.drop 11).take 8 = ["חד", "אמר", "מפני", "שמכשירה", "וחד", "אמר", "מפני", "שמפסידה"] ∧
     (context35bp7.drop 9).take 5 = ["הרי", "יש", "בה", "היתר", "אכילה"] ∧
     (words.drop 4).take 4 = ["דלית", "בה", "היתר", "אכילה:"]) ∧
    (choose true true concern ≠ fit true true ↔ concern = true) := by
  refine ⟨by decide, ?_⟩
  cases concern <;> decide

end Talmud.FitForEatingYetNotInitiallyChosen
