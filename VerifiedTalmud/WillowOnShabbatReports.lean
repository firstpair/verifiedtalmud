import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43b:7–8. The flags mark the seventh day falling on Shabbat and the rite overriding it. Bar Hedya denies the first and Ravin the second. A true flag means the rite is performed by taking the branch in hand. Standing it upright is the alternative. -/
namespace Talmud.WillowOnShabbatReports
open Catalog

def paragraph7 : List String := ["אינהו", "דידעי", "בקיבועא", "דירחא", "לידחי", "כי", "אתא", "בר", "הדיא", "אמר", "לא", "איקלע", "כי", "אתא", "רבין", "וכל", "נחותי", "אמרי", "איקלע", "ולא", "דחי"]
def paragraph8 : List String := ["ואלא", "קשיא", "אמר", "רב", "יוסף", "מאן", "לימא", "לן", "דערבה", "בנטילה", "דלמא", "בזקיפה"]

def words : List String := paragraph7 ++ paragraph8
abbrev overrides (occurs pushes : Bool) := occurs && pushes
abbrev conflict (taking : Bool) := taking

def inPassage (p : Person) : Bool :=
  if p = «bar-hedya» then decide ((words.drop 7).take 2 = ["בר", "הדיא"]) else
  if p = «ravin» then decide ((words.drop 14).take 1 = ["רבין"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 1 = ["יוסף"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «bar-hedya» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 7 = ["כי", "אתא", "בר", "הדיא", "אמר", "לא", "איקלע"] ∧
     (words.drop 12).take 9 = ["כי", "אתא", "רבין", "וכל", "נחותי", "אמרי", "איקלע", "ולא", "דחי"]) ∧
    (overrides false p = false ∧ overrides true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «bar-hedya» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 29).take 4 = ["דערבה", "בנטילה", "דלמא", "בזקיפה"]) ∧
    (conflict t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WillowOnShabbatReports
