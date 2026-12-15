import VerifiedTalmud.Catalog
/-! 68b:1. The string names the item, the flag marks Rabban Shimon ben Gamliel’s view. The Gemara reads shelahin as the fields around the city (Job 5:10, “sends waters upon the fields”), which the first tanna includes in the sale, but not the land registrar. Rabban Shimon ben Gamliel of this mishna is taken to be the Tanna of Usha, Rabban Shimon ben Gamliel II. The inputs are as before. Rabban Shimon ben Gamliel comes to say that even the land registrar is sold with the city. -/
namespace Talmud.LandRegistrarSoldWithTheCity
open Catalog

def words : List String := ["אלא", "למאן", "דאמר", "בר", "מחווניתא", "אמר", "תנא", "קמא", "גינונייתא", "ומהדר", "ליה", "רבן", "שמעון", "בן", "גמליאל", "בר", "מחווניתא", "מי", "סברת", "מאי", "שלחין", "גינונייתא", "לא", "מאי", "שלחין", "בגי", "דכתיב", "(איוב", "ה,", "י)", "ושולח", "מים", "על", "פני", "חוצות", "אבל", "בר", "מחווניתא", "לא", "מזדבן", "ואתא", "רבן", "שמעון", "בן", "גמליאל", "למימר", "דאפילו", "בר", "מחווניתא", "נמי", "מזדבן"]

abbrev soldWithCity (item : String) (rsbg : Bool) : Bool := decide (item = "surrounding fields") || (rsbg && decide (item = "land registrar"))

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 3 = ["מאי", "שלחין", "בגי"]) ∧
    (soldWithCity "surrounding fields" false = true ∧ soldWithCity "land registrar" false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 46).take 5 = ["דאפילו", "בר", "מחווניתא", "נמי", "מזדבן"]) ∧
    (soldWithCity "land registrar" true = true ∧ soldWithCity "surrounding fields" true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandRegistrarSoldWithTheCity
