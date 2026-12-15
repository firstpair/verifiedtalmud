import VerifiedTalmud.Catalog
/-! 17a:6–7. Measures are in handbreadths; a cubit is six handbreadths. They said open air disqualifies at three handbreadths and unfit roofing at four. Rabba argues from the mishna of the breached house that unfit roofing disqualifies only at four cubits, twenty-four handbreadths. Rabba is taken to be Rabbah bar Naḥmani. -/
namespace Talmud.AirThreeHandbreadthsBadRoofingFourCubits
open Catalog

def paragraph6 : List String := ["אמר", "רבה", "אשכחתינהו", "לרבנן", "דבי", "רב", "דיתבי", "וקאמרי", "אויר", "פוסל", "בשלשה", "סכך", "פסול", "פוסל", "בארבעה"]
def paragraph7 : List String := ["ואמינא", "להו", "אנא", "אויר", "דפוסל", "בשלשה", "מנא", "לכו", "דתנן", "הרחיק", "את", "הסיכוך", "מן", "הדפנות", "שלשה", "טפחים", "פסולה", "סכך", "פסול", "נמי", "לא", "ליפסיל", "אלא", "בארבע", "אמות", "דתנן", "בית", "שנפחת", "וסיכך", "על", "גביו", "אם", "יש", "בין", "הסיכוך", "לכותל", "ד'", "אמות", "פסולה"]

def words : List String := paragraph6 ++ paragraph7
abbrev airDisqualifies (handbreadths : Nat) : Bool := handbreadths ≥ 3
abbrev badRoofDisqualifies (handbreadths : Nat) (rabbaView : Bool) : Bool := if rabbaView then handbreadths ≥ 24 else handbreadths ≥ 4

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "אשכחתינהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 7 = ["אויר", "פוסל", "בשלשה", "סכך", "פסול", "פוסל", "בארבעה"]) ∧
    (airDisqualifies 3 = true ∧ badRoofDisqualifies 4 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 8 = ["סכך", "פסול", "נמי", "לא", "ליפסיל", "אלא", "בארבע", "אמות"]) ∧
    (badRoofDisqualifies 4 true = false ∧ badRoofDisqualifies 24 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AirThreeHandbreadthsBadRoofingFourCubits
