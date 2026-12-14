import VerifiedTalmud.Catalog
/-! 124a:9–10. The first flag marks a utensil whose use is permitted. The second marks a need for the utensil itself or its place, as opposed to moving it from sun to shade. Assume the dishes are no longer needed for use or for their place. Rav Safra answers from a different permission, which the model leaves outside the rule. -/
namespace Talmud.NehemiahVesselMovement
open Catalog

def paragraph9 : List String := ["אלא", "אמר", "רבא", "לצורך", "דבר", "שמלאכתו", "להיתר", "בין", "לצורך", "גופו", "בין", "לצורך", "מקומו", "שלא", "לצורך", "ואפ'", "מחמה", "לצל", "ודבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "ולצורך", "מקומו", "אין", "מחמה", "לצל", "לא", "ואתא", "רבי", "נחמיה", "למימר", "ואפילו", "דבר", "שמלאכתו", "להיתר", "לצורך", "גופו", "ולצורך", "מקומו", "אין", "מחמה", "לצל", "לא"]
def paragraph10 : List String := ["יתיב", "רב", "ספרא", "ורב", "אחא", "בר", "הונא", "ורב", "הונא", "בר", "חנינא", "ויתבי", "וקאמרי", "לרבה", "אליבא", "דרבי", "נחמיה", "הני", "קערות", "היכי", "מטלטלינן", "אמר", "להו", "רב", "ספרא", "מידי", "דהוה", "אגרף", "של", "רעי"]

def words : List String := paragraph9 ++ paragraph10
abbrev sagesMove (permittedUse need : Bool) := permittedUse || need
abbrev nehemiahMoves (_permittedUse need : Bool) := need

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 31).take 1 = ["נחמיה"]) else
  if p = «rav-safra» then decide ((words.drop 47).take 1 = ["ספרא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 58).take 1 = ["לרבה"]) else
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 49).take 3 = ["אחא", "בר", "הונא"]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 33).take 12 = ["ואפילו", "דבר", "שמלאכתו", "להיתר", "לצורך", "גופו", "ולצורך", "מקומו", "אין", "מחמה", "לצל", "לא"]) ∧
    (sagesMove p n ≠ nehemiahMoves p n ↔ p = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 62).take 4 = ["הני", "קערות", "היכי", "מטלטלינן"] ∧
     (words.drop 70).take 5 = ["מידי", "דהוה", "אגרף", "של", "רעי"]) ∧
    (nehemiahMoves p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NehemiahVesselMovement
