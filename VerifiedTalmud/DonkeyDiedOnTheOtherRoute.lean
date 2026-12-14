import VerifiedTalmud.Catalog
/-! 78a:8–9. The first flag marks a change of route, the second that the cause of death is tied to the route taken, the third Rabbi Meir’s view. The school of Rabbi Yannai: the air killed it; Rabbi Yosei bar Hanina: fatigue; Rabba: a snakebite. Each cause could come from the new route, so the renter is liable. The flags are as above. Rabbi Hiyya bar Abba says in Rabbi Yohanan’s name that the mishna follows Rabbi Meir: one who departs from the owner’s wishes is like a robber and liable for any death. Rabbi Meir is written as an abbreviation and is not named. -/
namespace Talmud.DonkeyDiedOnTheOtherRoute
open Catalog

def paragraph8 : List String := ["אמרי", "דבי", "ר'", "ינאי", "רישא", "שמתה", "מחמת", "אויר", "דאמרינן", "אוירא", "דהר", "קטלה", "ואמרינן", "אוירא", "דבקעה", "קטלה", "ר'", "יוסי", "בר", "חנינא", "אמר", "כגון", "שמתה", "מחמת", "אובצנא", "רבה", "אמר", "כגון", "שהכישה", "נחש"]
def paragraph9 : List String := ["רבי", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "הא", "מני", "ר\"מ", "היא", "דאמר", "כל", "המעביר", "על", "דעת", "של", "בעל", "הבית"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (deviated causeFromRoute meirView : Bool) := deviated && (causeFromRoute || meirView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 17).take 4 = ["יוסי", "בר", "חנינא", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 25).take 3 = ["רבה", "אמר", "כגון"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 31).take 4 = ["חייא", "בר", "אבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 3 = ["יוחנן", "הא", "מני"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["רבה", "אמר", "כגון", "שהכישה", "נחש"]) ∧
    (liable true true m = true ∧ liable false c m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 8 = ["דאמר", "כל", "המעביר", "על", "דעת", "של", "בעל", "הבית"]) ∧
    (liable true false true = true ∧ liable true false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DonkeyDiedOnTheOtherRoute
