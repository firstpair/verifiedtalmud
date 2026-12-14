import VerifiedTalmud.Catalog
/-! 95b:5–6. The flag marks the ferry arriving as he came on his way to Rav Ḥanan, his son-in-law. Rav reads it as a good sign. The flag marks meat that stayed under watch. Here it was left unattended when everyone went out. -/
namespace Talmud.FerryOmenAndMeat
open Catalog

def paragraph5 : List String := ["רב", "הוה", "קאזיל", "לבי", "רב", "חנן", "חתניה", "חזי", "מברא", "דקאתי", "לאפיה", "אמר", "מברא", "קאתי", "לאפי", "יומא", "טבא", "לגו"]
def paragraph6 : List String := ["אזל", "קם", "אבבא", "אודיק", "בבזעא", "דדשא", "חזי", "חיותא", "דתליא", "טרף", "אבבא", "נפוק", "אתו", "כולי", "עלמא", "לאפיה", "אתא", "טבחי", "נמי", "לא", "עלים", "רב", "עיניה", "מיניה", "אמר", "להו", "איכו", "השתא", "ספיתו", "להו", "איסורא", "לבני", "ברת", "לא", "אכל", "רב", "מההוא", "בישרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayEat (watched : Bool) := watched

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "הוה", "קאזיל"]) else
  if p = «rav-hanan» then decide ((words.drop 5).take 1 = ["חנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hanan» = true ∧
     (words.drop 12).take 6 = ["מברא", "קאתי", "לאפי", "יומא", "טבא", "לגו"]) ∧
    ((a && true) = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hanan» = true ∧
     (words.drop 51).take 5 = ["לא", "אכל", "רב", "מההוא", "בישרא"]) ∧
    (mayEat w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FerryOmenAndMeat
