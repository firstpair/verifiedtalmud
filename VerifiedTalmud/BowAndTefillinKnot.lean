import VerifiedTalmud.Catalog
/-! 97a:3–6. Rav Ḥisda infers that a bow is invalid. Abaye attributes to Rabbi Yehuda the view that a bow is a proper knot. The answer is that the bow is made in the form of their own knot. The first flag marks a bow, the second that form. -/
namespace Talmud.BowAndTefillinKnot
open Catalog

def paragraph3 : List String := ["וליענבינהו", "מיענב", "אמר", "רב", "חסדא", "זאת", "אומרת", "עניבה", "פסולה", "בתפילין"]
def paragraph4 : List String := ["אביי", "אמר", "רבי", "יהודה", "לטעמיה", "דאמר", "עניבה", "קשירה", "מעלייתא", "היא"]
def paragraph5 : List String := ["טעמא", "דעניבה", "קשירה", "מעלייתא", "היא", "הא", "לאו", "הכי", "עניב", "להו", "והאמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "קשר", "של", "תפילין", "הלכה", "למשה", "מסיני", "הוא", "ואמר", "רב", "נחמן", "ונוייהן", "לבר"]
def paragraph6 : List String := ["דעניב", "להו", "כעין", "קשירה", "דידהו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev bowValid (bowIsKnot : Bool) := bowIsKnot
abbrev acceptable (bow likeKnot : Bool) := !bow || likeKnot

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["רבי", "יהודה", "לטעמיה"]) else
  if p = «rav» then decide ((words.drop 38).take 2 = ["משמיה", "דרב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 49).take 1 = ["נחמן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 3 = ["עניבה", "פסולה", "בתפילין"] ∧
     (words.drop 16).take 4 = ["עניבה", "קשירה", "מעלייתא", "היא"]) ∧
    (bowValid k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 40).take 7 = ["קשר", "של", "תפילין", "הלכה", "למשה", "מסיני", "הוא"] ∧
     (words.drop 52).take 5 = ["דעניב", "להו", "כעין", "קשירה", "דידהו"]) ∧
    (acceptable true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BowAndTefillinKnot
