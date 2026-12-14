import VerifiedTalmud.Catalog
/-! 25a:7–8. The first flag says the plaster could stand by itself; the second takes Rabbah’s view. Where it stands by itself all agree it reduces the area. Rav Shimi has several namesakes and is not modeled. Rabbah says it stands for now and reduces the area; Rava says it is nothing. -/
namespace Talmud.PlasteredTreesReduceTheEnclosure
open Catalog

def paragraph7 : List String := ["רב", "שימי", "מתני", "לקולא", "טח", "בו", "טיט", "ויכול", "לעמוד", "בפני", "עצמו", "הוי", "מיעוט", "אינו", "יכול", "לעמוד", "בפני", "עצמו", "רבה", "אמר", "הוי", "מיעוט", "רבא", "אמר", "לא", "הוי", "מיעוט"]
def paragraph8 : List String := ["רבה", "אמר", "הוה", "מיעוט", "השתא", "מיהא", "קאי", "רבא", "אמר", "לא", "הוי", "מיעוט", "כיון", "דלא", "יכול", "למיקם", "בפני", "עצמו", "לא", "כלום", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev reducesArea (plasterStandsAlone rabbahView : Bool) := plasterStandsAlone || rabbahView

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 5 = ["רבה", "אמר", "הוי", "מיעוט", "רבא"]) else
  if p = «rava» then decide ((words.drop 34).take 6 = ["רבא", "אמר", "לא", "הוי", "מיעוט", "כיון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["טח", "בו", "טיט", "ויכול", "לעמוד", "בפני", "עצמו", "הוי", "מיעוט"]) ∧
    (reducesArea true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 3 = ["השתא", "מיהא", "קאי"]) ∧
    (reducesArea false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PlasteredTreesReduceTheEnclosure
