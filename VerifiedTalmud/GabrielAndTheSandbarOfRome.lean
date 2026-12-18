import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:15. Event 1 is the marriage to Pharaoh’s daughter, by Solomon; event 2 is planting a reed in the sea, by Gabriel. Pharaoh is named only as her father and is not linked. Plain Rabbi Yitzḥak is the catalog entry rabbi-yitzhak (the Amora). The first flag marks Solomon’s marriage, the second the reed in the sea; the sandbar gathered on it, and the great city of Rome was built on it. -/
namespace Talmud.GabrielAndTheSandbarOfRome
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "בשעה", "שנשא", "שלמה", "את", "בת", "פרעה", "ירד", "גבריאל", "ונעץ", "קנה", "בים", "והעלה", "שירטון", "ועליו", "נבנה", "כרך", "גדול", "שברומי"]

def actorOf (event : Nat) : Option Person := if event = 1 then some «king-solomon» else if event = 2 then some «gabriel» else none
abbrev cityRises (marriage reedPlanted : Bool) := marriage && reedPlanted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «king-solomon» then decide ((words.drop 4).take 2 = ["שנשא", "שלמה"]) else
  if p = «gabriel» then decide ((words.drop 9).take 2 = ["ירד", "גבריאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «pharaohs-daughter-wife-of-solomon» then decide ((words.drop 7).take 2 = ["בת", "פרעה"]) else
  false

theorem textualCase  :
    (participant «pharaohs-daughter-wife-of-solomon» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 3).take 6 = ["בשעה", "שנשא", "שלמה", "את", "בת", "פרעה"]) ∧
    (actorOf 1 = some «king-solomon» ∧ actorOf 2 = some «gabriel» ∧ actorOf 0 = none)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r m : Bool) :
    (participant «pharaohs-daughter-wife-of-solomon» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 14).take 7 = ["והעלה", "שירטון", "ועליו", "נבנה", "כרך", "גדול", "שברומי"]) ∧
    (cityRises true true = true ∧ cityRises false r = false ∧ cityRises m false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.GabrielAndTheSandbarOfRome
