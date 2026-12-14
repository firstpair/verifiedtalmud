import VerifiedTalmud.Catalog
/-! 24a:3–4. The first flag records an inclusive prohibition; the second takes Rabbi Shimon’s view, who does not accept one. Rabbi Shimon of the baraita is taken as Rabbi Shimon bar Yoḥai. An oath carries an offering only if it can be put both ways. Reish Lakish finds both; for Rabbi Yoḥanan the negative form is found and the positive is in question. -/
namespace Talmud.NoInclusiveProhibitionForRabbiShimon
open Catalog

def paragraph3 : List String := ["מידי", "הוא", "טעמא", "אלא", "משום", "איסור", "כולל", "רבי", "שמעון", "לטעמיה", "דלית", "ליה", "איסור", "כולל", "דתניא", "רבי", "שמעון", "אומר", "האוכל", "נבילה", "ביוה\"כ", "פטור"]
def paragraph4 : List String := ["בשלמא", "לריש", "לקיש", "משכחת", "לה", "בלאו", "והן", "אלא", "לר'", "יוחנן", "בשלמא", "לאו", "משכחת", "לה", "אלא", "הן", "היכי", "משכחת", "לה"]

def words : List String := paragraph3 ++ paragraph4
abbrev liableTwice (inclusive shimonView : Bool) := inclusive && !shimonView
abbrev invertible (negativeForm positiveForm : Bool) := negativeForm && positiveForm

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 3 = ["רבי", "שמעון", "לטעמיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["יוחנן", "בשלמא"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["רבי", "שמעון", "אומר", "האוכל", "נבילה"]) ∧
    (liableTwice i true = false ∧ liableTwice true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 5 = ["אלא", "הן", "היכי", "משכחת", "לה"]) ∧
    (invertible true p = p ∧ invertible false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoInclusiveProhibitionForRabbiShimon
