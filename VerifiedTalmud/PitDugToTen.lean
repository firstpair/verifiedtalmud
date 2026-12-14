import VerifiedTalmud.Catalog
/-! 51a:19–20. The number counts the diggers held liable. The Rabbis hold the last liable for everything; Rabbi holds the last for death and both for injury. The numbers are the handbreadths dug by each. Nine fall short of the ten that can kill, and the second digger’s one handbreadth completes the measure. -/
namespace Talmud.PitDugToTen
open Catalog

def paragraph19 : List String := ["מאי", "רבי", "ומאי", "רבנן", "דתניא", "אחד", "החופר", "בור", "תשעה", "ובא", "אחר", "והשלימה", "לעשרה", "האחרון", "חייב", "רבי", "אומר", "אחר", "אחרון", "למיתה", "ואחר", "שניהם", "לנזקין"]
def paragraph20 : List String := ["מאי", "טעמא", "דרבנן", "דאמר", "קרא", "(שמות", "כא,", "לג)", "כי", "יפתח", "וכי", "יכרה", "אם", "על", "פתיחה", "חייב", "על", "כרייה", "לא", "כל", "שכן", "אלא", "להביא", "כורה", "אחר", "כורה", "שסילק", "מעשה", "ראשון"]

def words : List String := paragraph19 ++ paragraph20
abbrev liableDiggers (rabbiView forDeath : Bool) : Nat := if rabbiView && !forDeath then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 8 = ["רבי", "אומר", "אחר", "אחרון", "למיתה", "ואחר", "שניהם", "לנזקין"]) ∧
    (liableDiggers true true = 1 ∧ liableDiggers true false = 2 ∧ liableDiggers false true = 1 ∧ liableDiggers false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 45).take 7 = ["להביא", "כורה", "אחר", "כורה", "שסילק", "מעשה", "ראשון"]) ∧
    (a = 9 → b = 1 → a < 10 ∧ a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PitDugToTen
