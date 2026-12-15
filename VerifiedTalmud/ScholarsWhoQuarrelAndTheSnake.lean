import VerifiedTalmud.Catalog
/-! 8a:10–11. First flag: they live in one city; second: they are courteous with each other in halakha. Rava says two scholars in one city who are not courteous with each other bring anger up. First flag: the animal kills; second: it eats what it kills. The lion and wolf kill and eat; the snake kills without eating, so it gains nothing, like the slanderer. Reish Lakish is written ר״ל, here the name, not לומר. -/
namespace Talmud.ScholarsWhoQuarrelAndTheSnake
open Catalog

def paragraph10 : List String := ["רבא", "אמר", "שני", "ת\"ח", "שיושבין", "בעיר", "אחת", "ואין", "נוחין", "זה", "לזה", "בהלכה", "מתקנאין", "באף", "ומעלין", "אותו", "שנאמר", "מקנה", "אף", "על", "עולה"]
def paragraph11 : List String := ["אמר", "ר\"ל", "מאי", "דכתיב", "אם", "ישוך", "הנחש", "בלא", "לחש", "ואין", "יתרון", "לבעל", "הלשון", "לעתיד", "לבא", "מתקבצות", "ובאות", "כל", "החיות", "אצל", "הנחש", "ואומרים", "לו", "ארי", "דורס", "ואוכל", "זאב", "טורף", "ואוכל", "אתה", "מה", "הנאה", "יש", "לך", "אמר", "להם", "ואין", "יתרון", "לבעל", "הלשון"]

def words : List String := paragraph10 ++ paragraph11
abbrev angerRises (sameCity courteous : Bool) : Bool := sameCity && !courteous
abbrev gains (kills eats : Bool) : Bool := kills && eats

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 5 = ["ואין", "נוחין", "זה", "לזה", "בהלכה"]) ∧
    (angerRises true false = true ∧ angerRises c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 3 = ["ארי", "דורס", "ואוכל"]) ∧
    (gains true true = true ∧ gains true false = false ∧ gains false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ScholarsWhoQuarrelAndTheSnake
