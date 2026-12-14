import VerifiedTalmud.Catalog
/-! 10a:7. The first flag says the knife cut a bone; the second that it cut skin. A bone certainly notches the knife, so the notch is ascribed to the bone whether or not skin was cut. Skin only possibly notches; the uncertain cause is considered only when no bone was cut, since a doubt does not override a certainty. -/
namespace Talmud.BoneCertainSkinDoubtful
open Catalog

def words : List String := ["בשלמא", "רב", "הונא", "כשמעתיה", "אלא", "רב", "חסדא", "מאי", "טעמא", "אמר", "לך", "עצם", "ודאי", "פוגם", "עור", "ספק", "פוגם", "ספק", "לא", "פוגם", "הוי", "ספק", "וודאי", "ואין", "ספק", "מוציא", "מידי", "ודאי"]

abbrev notchCause (boneCut skinCut : Bool) : String := if boneCut then "bone" else if skinCut then "doubt" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 3 = ["רב", "הונא", "כשמעתיה"]) else
  if p = «rav-chisda» then decide ((words.drop 4).take 3 = ["אלא", "רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 3 = ["עצם", "ודאי", "פוגם"]) ∧
    (notchCause true s = "bone") := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 5 = ["ואין", "ספק", "מוציא", "מידי", "ודאי"]) ∧
    (notchCause b true = (if b then "bone" else "doubt")) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BoneCertainSkinDoubtful
