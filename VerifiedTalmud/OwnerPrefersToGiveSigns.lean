import VerifiedTalmud.Catalog
/-! 27b:17–18. The finder cannot do himself a favour with property that is not his; in the model the finder’s consent alone does not allow returning the lost item by signs. The owner prefers to give signs and take the item, since he has no witnesses; so his consent suffices whatever the finder wants. -/
namespace Talmud.OwnerPrefersToGiveSigns
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "רב", "ספרא", "לרבא", "וכי", "אדם", "עושה", "טובה", "לעצמו", "בממון", "שאינו", "שלו"]
def paragraph18 : List String := ["אלא", "ניחא", "ליה", "לבעל", "אבידה", "למיהב", "סימנין", "ולמשקליה", "מידע", "ידע", "דעדים", "לית", "ליה", "ומימר", "אמר", "כולי", "עלמא", "לא", "ידעי", "סימנין", "מובהקים", "דידה", "ואנא", "יהיבנא", "סימנין", "מובהקים", "דידה", "ושקלנא", "לה"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayReturn (finderAgrees ownerAgrees : Bool) : Bool := ownerAgrees

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 2 = ["רב", "ספרא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["וכי", "אדם", "עושה", "טובה", "לעצמו", "בממון", "שאינו", "שלו"]) ∧
    (mayReturn true false = false ∧ (mayReturn f o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["ניחא", "ליה", "לבעל", "אבידה", "למיהב", "סימנין"]) ∧
    (mayReturn f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OwnerPrefersToGiveSigns
