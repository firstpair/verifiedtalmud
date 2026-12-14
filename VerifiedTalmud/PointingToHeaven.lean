import VerifiedTalmud.Catalog
/-! 48a:3. Record only the movement stated in the story. Rava points to the roof from where he sits. Rabbah addresses both of them. The model does not rank the two answers. -/
namespace Talmud.PointingToHeaven
open Catalog

def words : List String := ["אביי", "ורבא", "הוו", "יתבי", "קמיה", "דרבה", "אמר", "להו", "רבה", "למי", "מברכין", "אמרי", "ליה", "לרחמנא", "ורחמנא", "היכא", "יתיב", "רבא", "אחוי", "לשמי", "טללא", "אביי", "נפק", "לברא", "אחוי", "כלפי", "שמיא", "אמר", "להו", "רבה", "תרווייכו", "רבנן", "הויתו", "היינו", "דאמרי", "אינשי", "בוצין", "בוצין", "מקטפיה", "ידיע:"]

abbrev wentOutside (p : Person) : Bool := decide (p = «abaye»)
abbrev praised (p : Person) : Bool := decide (p = «abaye») || decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 1).take 1 = ["ורבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 1 = ["דרבה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 21).take 6 = ["אביי", "נפק", "לברא", "אחוי", "כלפי", "שמיא"]) ∧
    (wentOutside «abaye» = true ∧ wentOutside «rava» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 4 = ["רבא", "אחוי", "לשמי", "טללא"] ∧
     (words.drop 30).take 3 = ["תרווייכו", "רבנן", "הויתו"]) ∧
    (wentOutside «abaye» ≠ wentOutside «rava» ∧ praised «abaye» = praised «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PointingToHeaven
