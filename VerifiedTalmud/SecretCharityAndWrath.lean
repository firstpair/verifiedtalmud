import VerifiedTalmud.Catalog
/-! 9b:7. The pair records anger and wrath. The last flag selects Rabbi Yitzḥak’s reading. Moses feared two forces. Rabbi Yitzḥak has the gift subdue one. -/
namespace Talmud.SecretCharityAndWrath
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "גדול", "העושה", "צדקה", "בסתר", "יותר", "ממשה", "רבינו", "דאילו", "במשה", "רבינו", "כתיב", "(דברים", "ט,", "יט)", "כי", "יגורתי", "מפני", "האף", "והחמה", "ואילו", "בעושה", "צדקה", "כתיב", "(משלי", "כא,", "יד)", "מתן", "בסתר", "יכפה", "אף", "[ושחד", "בחיק", "חמה", "עזה]", "ופליגא", "דרבי", "יצחק", "דאמר", "ר'", "יצחק", "אף", "כופה", "חמה", "אינו", "כופה", "שנאמר", "ושחד", "בחיק", "חמה", "עזה", "אע\"פ", "ששוחד", "בחיק", "חמה", "עזה", "איכא", "דאמרי", "א\"ר", "יצחק", "כל", "דיין", "שנוטל", "שחד", "מביא", "חמה", "עזה", "לעולם", "[שנאמר", "ושחד", "בחיק", "וגו']"]

abbrev subdued (anger wrath : Bool) (yitzhak : Bool) : Bool × Bool := (anger, wrath && !yitzhak)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «moses» then decide ((words.drop 8).take 1 = ["ממשה"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 38).take 2 = ["דרבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 29).take 4 = ["מתן", "בסתר", "יכפה", "אף"]) ∧
    (subdued true true false = (true, true) ∧ subdued true true true = (true, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f s : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 43).take 5 = ["אף", "כופה", "חמה", "אינו", "כופה"]) ∧
    (f = 2 → s = 1 → f - s = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecretCharityAndWrath
