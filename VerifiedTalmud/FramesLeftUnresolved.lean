import VerifiedTalmud.Catalog
/-! 69a:12–14. Frames set in clay are attached and so are sold with the house; frames held by pegs remain an unresolved dilemma (teiku), modelled as none. The Amora Rabbi Elazar is taken to be Rabbi Elazar ben Pedat. Stands that move together with the bed are sold with it; only stands that do not move with it leave the dilemma unresolved. The flag marks stands that move with the bed. -/
namespace Talmud.FramesLeftUnresolved
open Catalog

def paragraph12 : List String := ["בעי", "רבי", "אלעזר", "מלבנות", "של", "פתחים", "מהו", "היכא", "דמחברי", "בטינא", "לא", "תיבעי", "לך", "דהא", "מחבר", "כי", "תיבעי", "לך", "דנקיטי", "בסיכי", "מאי", "תיקו"]
def paragraph13 : List String := ["בעי", "רבי", "זירא", "מלבנות", "של", "חלונות", "מהו", "מי", "אמרינן", "לנוי", "בעלמא", "הוא", "דעבידי", "או", "דלמא", "כיון", "דמחברי", "מחברי", "תיקו"]
def paragraph14 : List String := ["בעי", "רבי", "ירמיה", "מלבנות", "של", "כרעי", "המטה", "מהו", "כל", "היכא", "דמיטלטלי", "בהדה", "לא", "תיבעי", "לך", "דהא", "מיטלטלי", "כי", "תיבעי", "לך", "היכא", "דלא", "מיטלטלי", "מאי", "תיקו:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev doorFrameSold (setInClay : Bool) : Option Bool := if setInClay then some true else none
abbrev bedStandSold (movesWithBed : Bool) : Option Bool := if movesWithBed then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-zera» then decide ((words.drop 23).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 42).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 6 = ["היכא", "דמחברי", "בטינא", "לא", "תיבעי", "לך"]) ∧
    (doorFrameSold true = some true ∧ doorFrameSold false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 49).take 7 = ["כל", "היכא", "דמיטלטלי", "בהדה", "לא", "תיבעי", "לך"]) ∧
    (bedStandSold m = none ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FramesLeftUnresolved
