import VerifiedTalmud.Catalog
/-! 34a:3–4. The agent found the wife busy and was told to return the next day; the husband blessed on hearing it. Giddul bar Re’ilai has no catalog entry. A true second flag selects Rava’s view. -/
namespace Talmud.BlessingAtTheDelay
open Catalog

def paragraph3 : List String := ["גידול", "בר", "רעילאי", "שדר", "לה", "גיטא", "לדביתהו", "אזל", "שליחא", "אשכחה", "דהוה", "יתבה", "ונוולה", "אמר", "לה", "הא", "גיטיך", "אמרה", "ליה", "זיל", "השתא", "מיהא", "ותא", "למחר", "אזל", "לגביה", "וא\"ל", "פתח", "ואמר", "ברוך", "הטוב", "והמטיב"]
def paragraph4 : List String := ["אביי", "אמר", "ברוך", "הטוב", "והמטיב", "ולא", "בטל", "גיטא", "רבא", "אמר", "ברוך", "הטוב", "והמטיב", "ובטל", "גיטא"]

def words : List String := paragraph3 ++ paragraph4
abbrev billCancelled (blessed likeRava : Bool) := blessed && likeRava

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 32).take 3 = ["אביי", "אמר", "ברוך"]) else
  if p = «rava» then decide ((words.drop 40).take 3 = ["רבא", "אמר", "ברוך"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 5 = ["פתח", "ואמר", "ברוך", "הטוב", "והמטיב"]) ∧
    (billCancelled false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 10 = ["ולא", "בטל", "גיטא", "רבא", "אמר", "ברוך", "הטוב", "והמטיב", "ובטל", "גיטא"]) ∧
    (billCancelled true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BlessingAtTheDelay
