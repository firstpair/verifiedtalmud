import VerifiedTalmud.Catalog
/-! 23b:13–14. The flags mark that Rav Yosef fenced his field and that the goats broke through. Abaye expects to be told to fence; a fenced field defeats the claim. Where the animal broke through the fence, or the wall fell at night, the owner is still liable. -/
namespace Talmud.TarbuGoatsAndTheFence
open Catalog

def paragraph13 : List String := ["הנהו", "עיזי", "דבי", "תרבו", "דהוו", "מפסדי", "ליה", "לרב", "יוסף", "א\"ל", "לאביי", "זיל", "אימא", "להו", "למרייהו", "דליצנעינהו", "אמר", "ליה", "אמאי", "איזיל", "דאי", "אזילנא", "אמרי", "לי", "לגדור", "מר", "גדירא", "בארעיה"]
def paragraph14 : List String := ["ואי", "גדר", "שן", "דחייב", "רחמנא", "היכי", "משכחת", "לה", "כשחתרה", "אי", "נמי", "דנפיל", "גודא", "בליליא"]

def words : List String := paragraph13 ++ paragraph14
abbrev ownerLiable (fenced breached : Bool) := !fenced || breached

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["לרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["לאביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 3 = ["לגדור", "מר", "גדירא"]) ∧
    (ownerLiable true false = false ∧ ownerLiable false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 6 = ["כשחתרה", "אי", "נמי", "דנפיל", "גודא", "בליליא"]) ∧
    (ownerLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TarbuGoatsAndTheFence
