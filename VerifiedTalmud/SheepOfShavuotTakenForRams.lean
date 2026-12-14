import VerifiedTalmud.Catalog
/-! 49a:2–4. The flags mark Rabba’s view, a mistaken belief that the sheep were rams, and slaughter in the name of rams. Slaughtered in the name of sheep, they fulfil the obligation whatever was believed. If he thought they were rams and named them rams, Rav Ḥisda treats the mistaken change of designation as effective and the obligation unmet; Rabba holds a mistaken change is no change. -/
namespace Talmud.SheepOfShavuotTakenForRams
open Catalog

def paragraph2 : List String := ["תני", "רבה", "בר", "בר", "חנה", "קמיה", "דרב", "כבשי", "עצרת", "ששחטן", "לשום", "אילים", "כשרין", "ולא", "עלו", "לבעלים", "לשום", "חובה", "אמר", "ליה", "רב", "עלו", "ועלו"]
def paragraph3 : List String := ["אמר", "רב", "חסדא", "מסתברא", "מילתיה", "דרב", "בכסבור", "אילים", "ושחטן", "לשום", "כבשים", "שהרי", "כבשים", "לשום", "כבשים", "נשחטו"]
def paragraph4 : List String := ["אבל", "כסבור", "אילים", "ושחטן", "לשום", "אילים", "לא", "עקירה", "בטעות", "הויא", "עקירה", "ורבה", "אמר", "עקירה", "בטעות", "לא", "הויא", "עקירה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fulfillsObligation (rabbaView thoughtRams namedRams : Bool) := !namedRams || (rabbaView && thoughtRams)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["קמיה", "דרב"]) else
  if p = «rav-chisda» then decide ((words.drop 24).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 50).take 2 = ["ורבה", "אמר"]) else
  false

theorem textualCase (r t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 5 = ["שהרי", "כבשים", "לשום", "כבשים", "נשחטו"]) ∧
    (fulfillsObligation r t false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 52).take 5 = ["עקירה", "בטעות", "לא", "הויא", "עקירה"]) ∧
    (fulfillsObligation r true true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SheepOfShavuotTakenForRams
