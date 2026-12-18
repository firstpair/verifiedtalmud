import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8b:1–3. It must be written of both. Count closing up, giving birth and remembering. The verse for remembering names Sarah. -/
namespace Talmud.WomanAndRainExpressions
open Catalog

def paragraph1 : List String := ["נאמרה", "עצירה", "באשה", "שנאמר", "(בראשית", "כ,", "יח)", "כי", "עצר", "עצר", "ה'", "בעד", "כל", "רחם", "ונאמרה", "עצירה", "בגשמים", "דכתיב", "(דברים", "יא,", "יז)", "ועצר", "את", "השמים"]
def paragraph2 : List String := ["נאמר", "לידה", "באשה", "ונאמר", "לידה", "בגשמים", "נאמר", "לידה", "באשה", "דכתיב", "(בראשית", "ל,", "כג)", "ותהר", "ותלד", "בן", "ונאמר", "לידה", "בגשמים", "דכתיב", "(ישעיהו", "נה,", "י)", "והולידה", "והצמיחה"]
def paragraph3 : List String := ["נאמר", "פקידה", "באשה", "ונאמר", "פקידה", "בגשמים", "נאמר", "פקידה", "באשה", "דכתיב", "(בראשית", "כא,", "א)", "וה'", "פקד", "את", "שרה", "ונאמר", "פקידה", "בגשמים", "דכתיב", "(תהלים", "סה,", "י)", "פקדת", "הארץ", "ותשקקה", "רבת", "תעשרנה", "פלג", "אלהים", "מלא", "מים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev shared (saidOfWoman saidOfRain : Bool) := saidOfWoman && saidOfRain

def inPassage (p : Person) : Bool :=
  if p = «sarah» then decide ((words.drop 65).take 1 = ["שרה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph2.drop 20).take 3 = ["(ישעיהו", "נה,", "י)"]) else
  false

theorem textualCase (w r : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «sarah» = true ∧
     (words.drop 0).take 3 = ["נאמרה", "עצירה", "באשה"]) ∧
    (shared w r = true ↔ w = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (c b r : Nat) :
    (participant «isaiah» = true) ∧
    ((inPassage «sarah» = true ∧
     (words.drop 49).take 6 = ["נאמר", "פקידה", "באשה", "ונאמר", "פקידה", "בגשמים"]) ∧
    (c = 1 → b = 1 → r = 1 → c + b + r = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WomanAndRainExpressions
