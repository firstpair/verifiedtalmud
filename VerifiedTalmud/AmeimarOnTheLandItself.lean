import VerifiedTalmud.Catalog
/-! 83b:2–3. The first flag marks one who stands by it, the second Ameimar’s ruling. Asked by Rav Ashi about Rav Yosef’s distinction, Ameimar says he does not hold it: the land itself was acquired either way. The first flag marks the document holder, the second that the wording clearly gives him what he claims. The holder has the lower hand: he collects only what is clear. -/
namespace Talmud.AmeimarOnTheLandItself
open Catalog

def paragraph2 : List String := ["אמר", "אמימר", "הלכתא", "מגופה", "של", "קרקע", "קנו", "מידו", "אמר", "ליה", "רב", "אשי", "לאמימר", "בעורר", "או", "בעומד", "למאי", "נפקא", "מינה", "לכדרב", "יוסף", "אמר", "ליה", "לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי:"]
def paragraph3 : List String := ["אם", "כן", "למה", "כתב", "לה", "וכו':", "ותימא", "ליה", "מכל", "מילי", "סליקת", "נפשך", "אמר", "אביי", "יד", "בעל", "השטר", "על", "התחתונה"]

def words : List String := paragraph2 ++ paragraph3
abbrev landItself (standing ameimarRule : Bool) : Bool := standing || ameimarRule
abbrev collects (holder clear : Bool) : Bool := !holder || clear

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 2 = ["רב", "אשי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["לכדרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["הלכתא", "מגופה", "של", "קרקע", "קנו", "מידו"]) ∧
    (landItself s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h c : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 5 = ["יד", "בעל", "השטר", "על", "התחתונה"]) ∧
    (collects h c = true ↔ h = false ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.AmeimarOnTheLandItself
