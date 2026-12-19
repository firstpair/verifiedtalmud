import VerifiedTalmud.Catalog
/-! 75a:4. In Abaye’s objection, the comparison concerns whose live offerings are included in the teaching. With men included on the communal side, parallel scope forces inclusion on the individual side. Under Rav Yosef’s restriction the individual case excludes men because of laying on of hands. The conflict concerns this reading of the teaching before any revision. -/
namespace Talmud.IndividualAlongsideCommunity
open Catalog

def words : List String := ["קתני", "יחיד", "דומיא", "דציבור", "מה", "ציבור", "גברי", "אף", "יחיד", "גברי"]

def context74bp18 : List String := ["אמר", "רב", "יוסף", "בקרבן", "נשים", "אבל", "בקרבן", "אנשים", "לא"]
def context75ap1 : List String := ["איתיביה", "אביי", "קרבן", "יחיד", "שנתערב", "בקרבן", "יחיד", "וקרבן", "ציבור", "שנתערב", "בקרבן", "ציבור", "וקרבן", "יחיד", "וקרבן", "ציבור", "שנתערבו", "זה", "בזה", "נותן", "ד'", "מתנות", "מכל", "אחד", "ואחד", "ואם", "נתן", "מתנה", "מכל", "אחד", "יצא", "ואם", "נתן", "ארבע", "מכולן", "יצא"]
abbrev parallelOwners (individual publicMen : Bool) := individual = publicMen
def restricted (male : Bool) := !male
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context74bp18.drop 1).take 8 = ["רב", "יוסף", "בקרבן", "נשים", "אבל", "בקרבן", "אנשים", "לא"]) else
  if p = «abaye» then decide ((context75ap1.drop 0).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["קתני", "יחיד", "דומיא", "דציבור"]) ∧
    (((context75ap1.drop 2).take 10 = ["קרבן", "יחיד", "שנתערב", "בקרבן", "יחיד", "וקרבן", "ציבור", "שנתערב", "בקרבן", "ציבור"]) ∧ (parallelOwners i true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["מה", "ציבור", "גברי", "אף", "יחיד", "גברי"]) ∧
    (((context75ap1.drop 2).take 10 = ["קרבן", "יחיד", "שנתערב", "בקרבן", "יחיד", "וקרבן", "ציבור", "שנתערב", "בקרבן", "ציבור"]) ∧ (parallelOwners i true → restricted i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IndividualAlongsideCommunity
