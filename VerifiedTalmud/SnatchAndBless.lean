import VerifiedTalmud.Catalog
/-! 53b:26. Record the father who gives the advice to each son. The second report repeats the wording with Rav Huna and his son. -/
namespace Talmud.SnatchAndBless
open Catalog

def words : List String := ["אמר", "חייא", "בר", "רב", "בשלא", "אכל", "עמהן", "וכן", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "בשלא", "אכל", "עמהן", "א\"ל", "רב", "לחייא", "בריה", "ברי", "חטוף", "ובריך", "וכן", "אמר", "רב", "הונא", "לרבה", "בריה", "חטוף", "ובריך"]

abbrev advisedBy (p : Person) : Option Person := if p = «rav-hiyya-b-rav» then some «rav» else if p = «rabbah-b-rav-huna» then some «rav-huna» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 1).take 3 = ["חייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 19).take 2 = ["רב", "לחייא"]) else
  if p = «rav-huna» then decide ((words.drop 27).take 3 = ["רב", "הונא", "לרבה"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 29).take 2 = ["לרבה", "בריה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 12).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 20).take 5 = ["לחייא", "בריה", "ברי", "חטוף", "ובריך"]) ∧
    (advisedBy «rav-hiyya-b-rav» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 25).take 8 = ["וכן", "אמר", "רב", "הונא", "לרבה", "בריה", "חטוף", "ובריך"]) ∧
    (advisedBy «rabbah-b-rav-huna» = some «rav-huna» ∧ advisedBy «rav-nachman-b-yaakov» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SnatchAndBless
