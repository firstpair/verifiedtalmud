import VerifiedTalmud.Catalog
/-! 56a:14–16. One stands for the sword. Every death penalty stated for descendants of Noah is by the sword, whatever the mode for an Israelite. The first flag marks a curse by an appellation, the second Rabbi Meir’s view. The verse includes a gentile who curses by appellations, according to Rabbi Meir. -/
namespace Talmud.GentileCursesByAppellation
open Catalog

def paragraph14 : List String := ["תנו", "רבנן", "איש", "מה", "ת\"ל", "איש", "איש", "לרבות", "את", "העובדי", "כוכבים", "שמוזהרין", "על", "ברכת", "השם", "כישראל", "ואינן", "נהרגין", "אלא", "בסייף", "שכל", "מיתה", "האמורה", "בבני", "נח", "אינה", "אלא", "בסייף"]
def paragraph15 : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא", "ה'", "זו", "ברכת", "השם"]
def paragraph16 : List String := ["אמר", "ר'", "יצחק", "נפחא", "לא", "נצרכא", "אלא", "לרבותא", "הכינויין", "ואליבא", "דרבי", "מאיר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev execution (noahide : Bool) (israeliteMode : Nat) : Nat := if noahide then 1 else israeliteMode
abbrev gentileLiable (appellation meirView : Bool) : Bool := !appellation || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 38).take 3 = ["ר'", "יצחק", "נפחא"]) else
  if p = «rabbi-meir» then decide ((words.drop 47).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 8 = ["שכל", "מיתה", "האמורה", "בבני", "נח", "אינה", "אלא", "בסייף"]) ∧
    (execution true 4 = 1 ∧ execution false 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 8 = ["לא", "נצרכא", "אלא", "לרבותא", "הכינויין", "ואליבא", "דרבי", "מאיר"]) ∧
    (gentileLiable true true = true ∧ gentileLiable false m = true ∧ gentileLiable true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GentileCursesByAppellation
