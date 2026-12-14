import VerifiedTalmud.Catalog
/-! 54a:13–14. Code the custom of the people of Judea as 1 and that of the Galilee as 2. The flag marks Nehardea and its towns; otherwise Babylonia and its towns. The woman of Meḥoza married in Nehardea then comes before Rav Naḥman, taken as Rav Naḥman bar Yaakov, the judge of Nehardea. -/
namespace Talmud.JudeaOrGalileeContract
open Catalog

def paragraph13 : List String := ["וכך", "היו", "אנשי", "ירושלים", "וכו':", "אתמר", "רב", "אמר", "הלכה", "כאנשי", "יהודה", "ושמואל", "אמר", "הלכה", "כאנשי", "גליל"]
def paragraph14 : List String := ["בבל", "וכל", "פרוודהא", "נהוג", "כרב", "נהרדעא", "וכל", "פרוודהא", "נהוג", "כשמואל", "ההיא", "בת", "מחוזא", "דהות", "נסיבא", "לנהרדעא", "אתו", "לקמיה", "דרב", "נחמן", "שמעה", "לקלה", "דבת", "מחוזא", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev followsCustom (sage : Person) : Nat := if sage = «rav» then 1 else if sage = «shmuel-(amora)» then 2 else 0
abbrev placeRule (nehardea : Bool) : Person := if nehardea then «shmuel-(amora)» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 2 = ["ושמואל", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 35).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 10 = ["רב", "אמר", "הלכה", "כאנשי", "יהודה", "ושמואל", "אמר", "הלכה", "כאנשי", "גליל"]) ∧
    (followsCustom «rav» = 1 ∧ followsCustom «shmuel-(amora)» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 10 = ["בבל", "וכל", "פרוודהא", "נהוג", "כרב", "נהרדעא", "וכל", "פרוודהא", "נהוג", "כשמואל"]) ∧
    (followsCustom (placeRule true) = 2 ∧ followsCustom (placeRule false) = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudeaOrGalileeContract
