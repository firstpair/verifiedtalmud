import VerifiedTalmud.Catalog
/-! 51b:5–6. The first two flags record the words of the vow and the third a large fish. The verses use both words for the fish of Jonah. The model states the teaching of Rabbi Shimon ben Elazar. -/
namespace Talmud.FishVowSizes
open Catalog

def paragraph5 : List String := ["גמ׳", "תניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "דג", "שאני", "טועם", "אסור", "בגדולים", "ומותר", "בקטנים", "דגה", "שאני", "טועם", "אסור", "בקטנים", "ומותר", "בגדולים", "דג", "דגה", "שאני", "טועם", "אסור", "בין", "בגדולים", "בין", "בקטנים"]
def paragraph6 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ממאי", "דדג", "שאני", "טועם", "גדול", "הוא", "דכתיב", "(יונה", "ב,", "א)", "וימן", "י\"י", "דג", "גדול", "לבלוע", "את", "יונה", "והכתיב", "(יונה", "ב,", "ב)", "ויתפלל", "יונה", "אל", "י\"י", "אלהיו", "ממעי", "הדגה"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidden (dag dagah large : Bool) := (dag && large) || (dagah && !large)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["לאביי"]) else
  if p = «jonah» then decide ((words.drop 51).take 1 = ["יונה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 21).take 9 = ["דג", "דגה", "שאני", "טועם", "אסור", "בין", "בגדולים", "בין", "בקטנים"]) ∧
    (forbidden true true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d g l : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 47).take 5 = ["דג", "גדול", "לבלוע", "את", "יונה"] ∧
     (words.drop 61).take 2 = ["ממעי", "הדגה"]) ∧
    (forbidden d g l = true ↔ (d = true ∧ l = true) ∨ (g = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> cases l <;> decide

end Talmud.FishVowSizes
