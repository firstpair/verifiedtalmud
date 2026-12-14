import VerifiedTalmud.Catalog
/-! 81b:1–3. The first flag says the owner was present, the second that he was engaged in the work with the bailee. It emerged that at that hour he was drinking beer, so the exemption of safeguarding with the owner did not apply. The short man took the sheet without the owner’s knowledge, so it was no borrowing with the owner and the exemption did not apply. -/
namespace Talmud.SafeguardingWithTheOwner
open Catalog

def paragraph1 : List String := ["עד", "דאתא", "אגניב", "אתו", "לקמיה", "דרב", "פפא", "חייבינהו", "אמרו", "ליה", "רבנן", "לרב", "פפא", "הא", "שמירה", "בבעלים", "היא", "אכסיף", "לסוף", "איגלאי", "מילתא", "דההיא", "שעתא", "שכרא", "הוה", "שתי"]
def paragraph2 : List String := ["הנהו", "בי", "תרי", "דהוו", "קא", "מסגו", "באורחא", "חד", "אריך", "וחד", "גוצא", "אריכא", "רכיב", "חמרא", "והוה", "ליה", "סדינא", "גוצא", "מיכסי", "סרבלא", "וקא", "מסגי", "בכרעיה", "כי", "מטי", "לנהרא", "שקליה", "לסרבליה", "ואותביה", "עילוי", "חמרא", "ושקליה", "לסדיניה", "דההוא", "ואיכסי", "ביה", "שטפוה", "מיא", "לסדיניה"]
def paragraph3 : List String := ["אתא", "לקמיה", "דרבא", "חייביה", "אמרו", "ליה", "רבנן", "לרבא", "אמאי", "שאלה", "בבעלים", "היא", "אכסיף", "לסוף", "איגלאי", "מילתא", "דבלא", "דעתיה", "שקליה", "ובלא", "דעתיה", "אותביה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev exempt (withOwner ownersEngagement : Bool) : Bool := withOwner && ownersEngagement

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 3 = ["לקמיה", "דרב", "פפא"]) else
  if p = «rava» then decide ((words.drop 67).take 2 = ["דרבא", "חייביה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 8 = ["לסוף", "איגלאי", "מילתא", "דההיא", "שעתא", "שכרא", "הוה", "שתי"]) ∧
    (exempt true false = false ∧ exempt true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 81).take 6 = ["דבלא", "דעתיה", "שקליה", "ובלא", "דעתיה", "אותביה"]) ∧
    (exempt true false = false ∧ exempt false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SafeguardingWithTheOwner
