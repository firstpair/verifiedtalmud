import VerifiedTalmud.Catalog
/-! 25b:6–8. They are tied by their wings, as everyone ties them. The first flag says the feature is present, the second that it is common to all. Rabbi Abba bar Zavda in the name of Rav: where it is uncertain whether it was placed, one should not take it; if he took it, he should not put it back. The first flag says placement is uncertain, the second that he already took it. Rav Ukva bar Ḥama, who explains that the birds hop, is left unnamed. -/
namespace Talmud.BoundFledglingsPlacementDoubt
open Catalog

def paragraph6 : List String := ["ואמאי", "ליהוי", "קשר", "סימנא", "אמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב", "במקושרין", "בכנפיהן", "דכולי", "עלמא", "הכי", "מקטרי", "להו"]
def paragraph7 : List String := ["ולהוי", "מקום", "סימן", "אמר", "רב", "עוקבא", "בר", "חמא", "במדדין", "אי", "במדדין", "מעלמא", "אתו", "ומותרין"]
def paragraph8 : List String := ["איכא", "למימר", "מעלמא", "אתו", "ואיכא", "למימר", "אינש", "אצנעינהו", "והוה", "ליה", "ספק", "הינוח", "ואמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב", "כל", "ספק", "הינוח", "לכתחילה", "לא", "יטול", "ואם", "נטל", "לא", "יחזיר:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev isMark (feature common : Bool) : Bool := feature && !common
abbrev shouldHold (doubtPlaced alreadyTook : Bool) : Bool := !doubtPlaced || alreadyTook

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 4).take 8 = ["אמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב", "במקושרין"]) else
  if p = «rav» then decide ((words.drop 8).take 4 = ["זבדא", "אמר", "רב", "במקושרין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 7 = ["במקושרין", "בכנפיהן", "דכולי", "עלמא", "הכי", "מקטרי", "להו"]) ∧
    (isMark true true = false ∧ isMark true false = true ∧ isMark false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 51).take 9 = ["כל", "ספק", "הינוח", "לכתחילה", "לא", "יטול", "ואם", "נטל", "לא"]) ∧
    (shouldHold true false = false ∧ shouldHold true true = true ∧ shouldHold false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BoundFledglingsPlacementDoubt
