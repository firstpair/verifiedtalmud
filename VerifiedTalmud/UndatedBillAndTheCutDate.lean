import VerifiedTalmud.Catalog
/-! 17b:9–10. The first flag is a date in the bill; the second is that she has already remarried. The child is of unflawed lineage after the fact, while the Sages’ ordinance bars marrying on it at the outset. The bill was dated when written, so cutting the date later does not change the ruling. -/
namespace Talmud.UndatedBillAndTheCutDate
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "ג'", "גיטין", "פסולים", "ואם", "ניסת", "הולד", "כשר", "מה", "הועילו", "חכמים", "בתקנתן", "אהנו", "דלכתחילה", "לא", "תינשא"]
def paragraph10 : List String := ["גזייה", "לזמן", "דידיה", "ויהביה", "ניהלה", "מאי", "אמר", "ליה", "לרמאי", "לא", "חיישינן"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayMarry (dated alreadyMarried : Bool) := dated || alreadyMarried
abbrev mayUse (datedWhenWritten dateCutLater : Bool) := datedWhenWritten

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 5 = ["פסולים", "ואם", "ניסת", "הולד", "כשר"]) ∧
    (mayMarry d m = false ↔ (d = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 3 = ["לרמאי", "לא", "חיישינן"]) ∧
    (mayUse true c = true ∧ mayUse false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UndatedBillAndTheCutDate
