import VerifiedTalmud.Catalog
/-! 140a:18. Record the chain of the answer. The ruling is to soak in cold water and leave it in the sun. The first sage asked, Rav Adda bar Ahava, had no answer and is left out because of his namesakes. -/
namespace Talmud.SoakingAsafoetidaInquiry
open Catalog

def words : List String := ["אמר", "להו", "לשתות", "לא", "קמיבעיא", "לי", "כי", "קא", "מיבעיא", "לי", "לשרות", "מאי", "אמר", "להו", "רב", "חייא", "בר", "אבין", "בדידי", "הוה", "עובדא", "ואתאי", "שאילתיה", "לרב", "אדא", "בר", "אהבה", "ולא", "הוה", "בידיה", "אתאי", "שאילתיה", "לרב", "הונא", "ואמר", "הכי", "קאמר", "רב", "שורה", "בצונן", "ומניח", "בחמה"]

abbrev source (p : Person) : Option Person := if p = «rav-hiyya-b-avin» then some «rav-huna» else if p = «rav-huna» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 15).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-huna» then decide ((words.drop 32).take 2 = ["לרב", "הונא"]) else
  if p = «rav» then decide ((words.drop 36).take 2 = ["קאמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 12 = ["אתאי", "שאילתיה", "לרב", "הונא", "ואמר", "הכי", "קאמר", "רב", "שורה", "בצונן", "ומניח", "בחמה"]) ∧
    (source «rav-hiyya-b-avin» = some «rav-huna» ∧ source «rav-huna» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 3 = ["ולא", "הוה", "בידיה"]) ∧
    (source «rav» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoakingAsafoetidaInquiry
