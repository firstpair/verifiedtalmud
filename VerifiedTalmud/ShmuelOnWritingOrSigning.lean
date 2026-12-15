import VerifiedTalmud.Catalog
/-! 66b:8–9. The edition explains that if signatures alone are required the text can be delegated. If the addressees must write the document they cannot delegate its text. The mishna addresses two with “give” and three with “write and give”. Neither combines the number two with the latter wording. The passage proposes this evidence. -/
namespace Talmud.ShmuelOnWritingOrSigning
open Catalog

def paragraph8 : List String := ["אלא", "לשמואל", "הא", "קא", "מיבעיא", "ליה", "האי", "כתובו", "אי", "כתב", "ידן", "אי", "כתב", "הגט"]
def paragraph9 : List String := ["ותיפשוט", "ליה", "ממתני'", "אמר", "לשנים", "תנו", "גט", "לאשתי", "או", "לשלשה", "כתבו", "גט", "ותנו", "לאשתי", "הרי", "אלו", "יכתבו", "ויתנו"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayDelegateText (signaturesOnly : Bool) := signaturesOnly
abbrev mishnaOrders : List (Nat × String) := [(2,"give"),(3,"write and give")]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 8 = ["האי", "כתובו", "אי", "כתב", "ידן", "אי", "כתב", "הגט"]) ∧
    (mayDelegateText true = true ∧ mayDelegateText false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 5 = ["אמר", "לשנים", "תנו", "גט", "לאשתי"] ∧
     (words.drop 22).take 6 = ["או", "לשלשה", "כתבו", "גט", "ותנו", "לאשתי"]) ∧
    (mishnaOrders.length = 2 ∧ (2,"write and give") ∉ mishnaOrders) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelOnWritingOrSigning
