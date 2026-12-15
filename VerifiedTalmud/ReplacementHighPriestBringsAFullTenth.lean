import VerifiedTalmud.Catalog
/-! 51b:10–12. The number counts half-tenths in a tenth of an ephah; the flag marks a replacement priest. Rabbi Shimon learns from “it” that he brings neither a half from home nor the first one’s half, but a full tenth. Source 1 is the heirs, 2 the public; the flag marks that heirs exist. Rabbi Shimon reads “a statute forever” as public funds; Rabbi Yehuda has the heirs bring it, and reads the phrase as “forever”. -/
namespace Talmud.ReplacementHighPriestBringsAFullTenth
open Catalog

def paragraph10 : List String := ["ור\"ש", "האי", "אותה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכ\"ג", "שמת", "ומינו", "אחר", "תחתיו", "שלא", "יביא", "חצי", "עשרון", "מביתו", "ולא", "חצי", "עשרון", "של", "ראשון"]
def paragraph11 : List String := ["ותיפוק", "ליה", "מן", "ומחציתה", "וי\"ו", "לא", "דריש"]
def paragraph12 : List String := ["ורבי", "יהודה", "האי", "חק", "עולם", "מאי", "עביד", "ליה", "חוקה", "לעולם", "תהא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev halvesBrought (halvesInTenth : Nat) (replacement : Bool) : Nat := if replacement then halvesInTenth else halvesInTenth / 2
abbrev sourceOf (p : Person) (heirs : Bool) : Nat := if p = «rabbi-yehudah-b-ilai» then (if heirs then 1 else 0) else 2

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["שלא", "יביא", "חצי", "עשרון", "מביתו"]) ∧
    (n = 2 → halvesBrought n true = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 8 = ["ורבי", "יהודה", "האי", "חק", "עולם", "מאי", "עביד", "ליה"]) ∧
    (sourceOf «shimon-bar-yochai» h = 2 ∧ sourceOf «rabbi-yehudah-b-ilai» true = 1) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ReplacementHighPriestBringsAFullTenth
