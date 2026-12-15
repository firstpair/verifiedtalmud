import VerifiedTalmud.Catalog
/-! 15b:10–11. The flags mark a predator and one who harms with the tongue. Lion and wolf benefit from their prey; the serpent, like the slanderer, gains nothing. To the heavens, says Reish Lakish; he also tells the serpent parable. -/
namespace Talmud.ReishLakishOnTheSerpent
open Catalog

def paragraph10 : List String := ["ואמר", "ריש", "לקיש", "מאי", "דכתיב", "(קהלת", "י,", "יא)", "אם", "ישוך", "הנחש", "בלא", "לחש", "ואין", "יתרון", "לבעל", "הלשון", "לעתיד", "לבא", "מתקבצות", "כל", "החיות", "ובאות", "אצל", "נחש", "ואומרות", "ארי", "דורס", "ואוכל", "זאב", "טורף", "ואוכל", "אתה", "מה", "הנאה", "יש", "לך", "אומר", "להם", "וכי", "מה", "יתרון", "לבעל", "הלשון"]
def paragraph11 : List String := ["ואמר", "ריש", "לקיש", "כל", "המספר", "לשון", "הרע", "מגדיל", "עונות", "עד", "לשמים", "שנאמר", "(תהלים", "עג,", "ט)", "שתו", "בשמים", "פיהם", "ולשונם", "תהלך", "בארץ"]

def words : List String := paragraph10 ++ paragraph11
abbrev advantage (predator speaker : Bool) : Bool := predator && !speaker
abbrev teller : Person := «rabbi-shimon-b-lakish»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 10 = ["ארי", "דורס", "ואוכל", "זאב", "טורף", "ואוכל", "אתה", "מה", "הנאה", "יש"]) ∧
    (advantage p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 51).take 4 = ["מגדיל", "עונות", "עד", "לשמים"]) ∧
    (teller = «rabbi-shimon-b-lakish» ∧ advantage true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReishLakishOnTheSerpent
