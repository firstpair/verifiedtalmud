import VerifiedTalmud.Catalog
/-! 62a:16–17. A true flag records that the waving, itself only a remnant of the commandment, was done. A true flag marks a gesture that provokes the accuser, which is the reason given for rejecting it. -/
namespace Talmud.RemnantOfCommandmentRestrains
open Catalog

def paragraph16 : List String := ["אמר", "רבי", "יוסי", "בר", "רב", "אבין", "זאת", "אומרת", "שירי", "מצוה", "מעכבים", "את", "הפורענות", "דהא", "תנופה", "שירי", "מצוה", "היא", "ועוצרת", "רוחות", "רעות", "וטללים", "רעים", "אמר", "רבה", "וכן", "לולב"]
def paragraph17 : List String := ["רב", "אחא", "בר", "יעקב", "ממטי", "ליה", "ומייתי", "ליה", "ומחוי", "הכי", "ואמר", "גירא", "בעינא", "דשטנא", "ולאו", "מילתא", "היא", "משום", "דאתי", "לאתגרויי", "ביה"]

def words : List String := paragraph16 ++ paragraph17
abbrev restrains (waved : Bool) := waved
abbrev proper (provokes : Bool) := !provokes

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 2).take 4 = ["יוסי", "בר", "רב", "אבין"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 23).take 2 = ["אמר", "רבה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 28).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 8).take 5 = ["שירי", "מצוה", "מעכבים", "את", "הפורענות"]) ∧
    (restrains w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 41).take 7 = ["ולאו", "מילתא", "היא", "משום", "דאתי", "לאתגרויי", "ביה"]) ∧
    (proper p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RemnantOfCommandmentRestrains
