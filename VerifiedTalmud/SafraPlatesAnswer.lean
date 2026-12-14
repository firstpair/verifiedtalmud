import VerifiedTalmud.Catalog
/-! 124a:11. The flag records that the plates are treated like a vessel of refuse, which may be removed. Record the attribution Rabba gives in replying to Abaye. -/
namespace Talmud.SafraPlatesAnswer
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרבה", "למר", "אליבא", "דרבי", "נחמיה", "הני", "קערות", "היכי", "מטלטלינן", "להו", "אמר", "ליה", "רב", "ספרא", "חברין", "תרגמה", "מידי", "דהוה", "אגרף", "של", "רעי"]

abbrev movable (likeChamberPot : Bool) := likeChamberPot
abbrev credited (p : Person) : Option Person := if p = «rabbah-b-nachmani» then some «rav-safra» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 7).take 1 = ["נחמיה"]) else
  if p = «rav-safra» then decide ((words.drop 16).take 1 = ["ספרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 19).take 5 = ["מידי", "דהוה", "אגרף", "של", "רעי"]) ∧
    (movable c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 15).take 4 = ["רב", "ספרא", "חברין", "תרגמה"]) ∧
    (credited «rabbah-b-nachmani» = some «rav-safra» ∧ credited «abaye» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SafraPlatesAnswer
