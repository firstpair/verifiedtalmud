import VerifiedTalmud.Catalog
/-! 19b:3–4. The flag says whether for plants; gentle. Downpour. -/
namespace Talmud.RainForPlantsNotTrees
open Catalog

def paragraph3 : List String := ["ירדו", "לצמחין", "אבל", "לא", "לאילן:", "בשלמא", "לצמחים", "ולא", "לאילן", "משכחת", "לה", "דאתא", "ניחא", "ולא", "אתיא", "רזיא", "לאילן", "ולא", "לצמחין", "דאתיא", "רזיא", "ולא", "אתיא", "ניחא"]
def paragraph4 : List String := ["לזה", "ולזה", "אבל", "לא", "לבורות", "ולא", "לשיחין", "ומערות", "משכחת", "לה", "דאתיא", "רזיא", "וניחא", "מיהו", "טובא", "לא", "אתיא", "אלא", "הא", "דתניא", "ירדו", "לבורות", "לשיחין", "ולמערות", "אבל", "לא", "לזה", "ולזה", "היכי", "משכחת", "לה", "דאתיא", "בשפיכותא"]

def words : List String := paragraph3 ++ paragraph4
abbrev gentle4308 (plants : Bool) : Bool := plants

theorem textualCase  :
    ((words.drop 11).take 5 = ["דאתא", "ניחא", "ולא", "אתיא", "רזיא"]) ∧
    (gentle4308 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 2 = ["דאתיא", "בשפיכותא"]) ∧
    (gentle4308 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainForPlantsNotTrees
