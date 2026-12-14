import VerifiedTalmud.Catalog
/-! 78a:8–10. The first flag selects the view of Naḥum the Mede, who holds that the vessels go with the donkey; the second says the seller added “all that is on it”. Then everything is sold on either view. The Gemara rereads it as “all that is fit to be on it”, so for the Rabbis the vessels are not sold without that clause, while Naḥum the Mede includes them. -/
namespace Talmud.DonkeyAndAllThatIsOnIt
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "בעודן", "עליו", "מחלוקת", "אבל", "בשאינן", "עליו", "מודה", "להו", "נחום", "המדי", "או", "דלמא", "בשאינן", "עליו", "מחלוקת", "אבל", "בעודן", "עליו", "מודו", "ליה", "רבנן", "לנחום", "תא", "שמע", "ובזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שעליו", "הרי", "כולן", "מכורין"]
def paragraph9 : List String := ["אי", "אמרת", "בשלמא", "בעודן", "עליו", "מחלוקת", "הא", "מני", "רבנן", "היא", "אלא", "אי", "אמרת", "בשאין", "עודן", "עליו", "מחלוקת", "אבל", "בעודן", "עליו", "דברי", "הכל", "מכורין", "הא", "מני"]
def paragraph10 : List String := ["לעולם", "בשאין", "עודן", "עליו", "מחלוקת", "ורבנן", "היא", "ואימא", "ובזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שראוי", "להיות", "עליו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev vesselsSold (nahumView saidAllOnIt : Bool) : Bool := nahumView || saidAllOnIt

def inPassage (p : Person) : Bool :=
  if p = «nahum-hamedi» then decide ((words.drop 9).take 3 = ["להו", "נחום", "המדי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 29).take 7 = ["הוא", "וכל", "מה", "שעליו", "הרי", "כולן", "מכורין"]) ∧
    (vesselsSold n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 68).take 10 = ["ואימא", "ובזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שראוי", "להיות", "עליו"]) ∧
    (vesselsSold false false = false ∧ vesselsSold true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyAndAllThatIsOnIt
