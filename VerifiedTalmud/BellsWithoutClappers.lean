import VerifiedTalmud.Catalog
/-! 58b:7–9. The first flag marks a clapper, the second a bell worn by an adult as an ornament. With a clapper they are impure, without one pure, unless worn as an adult’s ornament. The first flag marks a removed clapper, the second one a layman can put back. Since a layman can restore it, the impurity remains. -/
namespace Talmud.BellsWithoutClappers
open Catalog

def paragraph7 : List String := ["ורמינהו", "העושה", "זגין", "למכתשת", "ולעריסה", "ולמטפחות", "ספרים", "ולמטפחות", "תינוקות", "יש", "להם", "עינבל", "טמאין", "אין", "להם", "עינבל", "טהורין", "ניטלו", "עינבליהן", "עדיין", "טומאתן", "עליהם"]
def paragraph8 : List String := ["ה\"מ", "בתינוק", "דלקלא", "עבידי", "ליה", "אבל", "גדול", "תכשיט", "הוא", "ליה", "אע\"ג", "דלית", "ליה", "עינבל:"]
def paragraph9 : List String := ["אמר", "מר", "ניטלו", "עינבליהן", "עדיין", "טומאתן", "עליהן", "למאי", "חזו", "אמר", "אביי", "הואיל", "שההדיוט", "יכול", "להחזירו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev bellImpure (hasClapper adultOrnament : Bool) : Bool := hasClapper || adultOrnament
abbrev stillImpure (removed layRestorable : Bool) : Bool := !removed || layRestorable

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 45).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 8 = ["יש", "להם", "עינבל", "טמאין", "אין", "להם", "עינבל", "טהורין"]) ∧
    (bellImpure true false = true ∧ bellImpure false false = false ∧ bellImpure false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 47).take 4 = ["הואיל", "שההדיוט", "יכול", "להחזירו"]) ∧
    (stillImpure true true = true ∧ stillImpure true false = false ∧ stillImpure false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BellsWithoutClappers
