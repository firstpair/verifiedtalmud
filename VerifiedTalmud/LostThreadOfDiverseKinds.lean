import VerifiedTalmud.Catalog
/-! 61b:6–9. It was dyed and no thread took the dye differently. All three: combed, spun and woven. Rav Aḥa son of Rav Yeiva, who reports the ruling, has no catalog entry. -/
namespace Talmud.LostThreadOfDiverseKinds
open Catalog

def paragraph6 : List String := ["אמר", "רפרם", "בר", "פפא", "אמר", "רב", "חסדא", "בגד", "שאבד", "בו", "כלאים", "צובעו", "ומותר", "א\"ל", "רבא", "לרפרם", "בר", "פפא", "מנא", "ליה", "לסבא", "הא"]
def paragraph7 : List String := ["א\"ל", "מתני'", "היא", "דתנן", "בודק", "עד", "שמגיע", "לסלע", "ואי", "ליכא", "אימר", "עורב", "נטלה", "הכי", "נמי", "עמרא", "וכיתנא", "בהדדי", "לא", "סליק", "להו", "צבעא", "וכיון", "דלא", "ידיע", "אימר", "מנתר", "נתר"]
def paragraph8 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "ייבא", "משמיה", "דמר", "זוטרא", "האי", "מאן", "דרמי", "חוטא", "דכיתנא", "בגלימיה", "דעמרא", "ונתקיה", "ולא", "ידע", "אי", "נתיק", "אי", "לא", "נתיק", "שפיר", "דמי"]
def paragraph9 : List String := ["מ\"ט", "מדאורייתא", "שעטנז", "כתיב", "עד", "שיהיה", "שוע", "טווי", "ונוז", "ורבנן", "הוא", "דגזרו", "ביה", "וכיון", "דלא", "ידע", "אי", "נתקיה", "שרי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev mayWear (dyed differenceSeen : Bool) := dyed && !differenceSeen
abbrev torahKilayim (combed spun woven : Bool) := combed && spun && woven

def inPassage (p : Person) : Bool :=
  if p = «rafram-(i)» then decide ((words.drop 0).take 4 = ["אמר", "רפרם", "בר", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 4).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["רבא", "לרפרם"]) else
  if p = «mar-zutra» then decide ((words.drop 56).take 3 = ["משמיה", "דמר", "זוטרא"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 7).take 6 = ["בגד", "שאבד", "בו", "כלאים", "צובעו", "ומותר"]) ∧
    (mayWear d s = true ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (c s w : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 80).take 5 = ["עד", "שיהיה", "שוע", "טווי", "ונוז"]) ∧
    (torahKilayim c s w = true ↔ c = true ∧ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases w <;> decide

end Talmud.LostThreadOfDiverseKinds
