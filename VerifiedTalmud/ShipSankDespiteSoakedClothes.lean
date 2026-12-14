import VerifiedTalmud.Catalog
/-! 153a:9–10. The first flag marks a deed written to take effect in life and in death, the second that the giver recovered. Rava ruled by his own view that such a gift cannot be retracted. The first flag marks that a substitute fulfilment was tried, the second that it worked; his clothes were soaked, yet the ship sank. Rav Pappa, son of Rav Ḥanan, the scribe Rava sent, has no catalog entry and is not linked. -/
namespace Talmud.ShipSankDespiteSoakedClothes
open Catalog

def paragraph9 : List String := ["ההיא", "דאתאי", "לקמיה", "דרבא", "עבד", "לה", "רבא", "כשמעתיה", "הוה", "קא", "טרדא", "ליה"]
def paragraph10 : List String := ["אמר", "ליה", "לרב", "פפא", "בריה", "דרב", "חנן", "ספריה", "זיל", "כתוב", "לה", "וכתוב", "בה", "שוכר", "עליהן", "או", "מטען", "אמרה", "ליטבע", "ארביה", "אטעויי", "קא", "מטעית", "לי", "אמשינהו", "למניה", "דרבא", "במיא", "ואפי'", "הכי", "לא", "איפרק", "מטיבעא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev canRetract (lifeAndDeath recovered : Bool) := recovered && !lifeAndDeath
abbrev escapesCurse (substituteTried substituteWorked : Bool) := substituteTried && substituteWorked

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["לקמיה", "דרבא"]) else
  false

theorem textualCase (r l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["עבד", "לה", "רבא", "כשמעתיה"]) ∧
    (canRetract true r = false ∧ canRetract false true = true ∧ canRetract l false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 4 = ["אמשינהו", "למניה", "דרבא", "במיא"]) ∧
    (escapesCurse true false = false ∧ escapesCurse false w = false ∧ escapesCurse true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ShipSankDespiteSoakedClothes
