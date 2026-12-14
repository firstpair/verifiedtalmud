import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:2–3. The first flag marks exposed dress, the second a minor. Abaye’s reply to Ulla bar Rav gives a reason that does not depend on age. The honour of the congregation is the reason given for both cases. -/
namespace Talmud.MinorInTornClothes
open Catalog

def paragraph2 : List String := ["פוחח", "פורס", "על", "שמע", "וכו':", "בעא", "מיניה", "עולא", "בר", "רב", "מאביי", "קטן", "פוחח", "מהו", "שיקרא", "בתורה"]
def paragraph3 : List String := ["אמר", "ליה", "ותיבעי", "לך", "ערום", "ערום", "מאי", "טעמא", "לא", "משום", "כבוד", "צבור", "הכא", "נמי", "משום", "כבוד", "צבור:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayRead (exposed _minor : Bool) := !exposed

def inPassage (p : Person) : Bool :=
  if p = «ulla-b-rav» then decide ((words.drop 7).take 3 = ["עולא", "בר", "רב"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["מאביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ulla-b-rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 5 = ["קטן", "פוחח", "מהו", "שיקרא", "בתורה"]) ∧
    (mayRead e true = mayRead e false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e m : Bool) :
    (inPassage «ulla-b-rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 12 = ["ערום", "מאי", "טעמא", "לא", "משום", "כבוד", "צבור", "הכא", "נמי", "משום", "כבוד", "צבור:"]) ∧
    (mayRead e m = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

end Talmud.MinorInTornClothes
