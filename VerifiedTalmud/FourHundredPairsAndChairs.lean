import VerifiedTalmud.Catalog
/-! 31a:5. The account of Rav Huna bar Ḥiyya mentions Rabbah and Rav Yosef with four hundred pairs of scholars and four hundred seats. Counting the pairs alone, there is one seat per pair and four hundred fewer seats than individuals. The last clause distinguishes the two named visitors. The negation follows Rav Yosef’s name and is absent from the final report of Rabbah’s going. -/
namespace Talmud.FourHundredPairsAndChairs
open Catalog

def words : List String := ["רב", "הונא", "בר", "חייא", "איצטריכא", "ליה", "שעתא", "הוה", "עייל", "גביה", "רבה", "ורב", "יוסף", "וארבע", "מאה", "זוגא", "דרבנן", "שמע", "דאתו", "קטיר", "להו", "ארבע", "מאה", "תכתקי", "לסוף", "שמעו", "דנעשה", "גבאי", "שלחו", "ליה", "זיל", "לחשיבותיה", "זיל", "לקדמותיה", "שלח", "להו", "הדרי", "בי", "רב", "יוסף", "לא", "אזל", "רבה", "אזל"]

def visit (pairs chairs : Nat) := pairs = 400 ∧ chairs = 400

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 0).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 38).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (p c : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 7 = ["רבה", "ורב", "יוסף", "וארבע", "מאה", "זוגא", "דרבנן"] ∧
     (words.drop 19).take 5 = ["קטיר", "להו", "ארבע", "מאה", "תכתקי"]) ∧
    (visit p c → p=c ∧ 2*p-c = 400) := by
  refine ⟨by decide, ?_⟩
  unfold visit
  omega

theorem consequence  :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 38).take 6 = ["רב", "יוסף", "לא", "אזל", "רבה", "אזל"]) ∧
    (words.drop (words.length-6) = ["רב","יוסף","לא","אזל","רבה","אזל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourHundredPairsAndChairs
