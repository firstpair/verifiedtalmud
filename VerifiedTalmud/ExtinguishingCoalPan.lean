import VerifiedTalmud.Catalog
/-! 46b:2–4. The first flag marks a prohibition fully permitted for the public, as Rav Ḥisda holds of the Sabbath. Otherwise only the start overrides. True records liability and false exemption, as stated for each. -/
namespace Talmud.ExtinguishingCoalPan
open Catalog

def paragraph2 : List String := ["לרב", "חסדא", "לא", "קשיא", "סופו", "כתחילתו", "(תחילתו)", "לית", "ליה", "שבת", "דהותרה", "היא", "בציבור", "סופו", "נמי", "דחי"]
def paragraph3 : List String := ["טומאה", "דדחויה", "היא", "בציבור", "תחלתו", "דעיקר", "כפרה", "דחי", "סופו", "דלאו", "עיקר", "כפרה", "לא", "דחי"]
def paragraph4 : List String := ["איתמר", "המכבה", "אש", "מחתה", "ומנורה", "אביי", "אמר", "חייב", "רבא", "אמר", "פטור"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev overrides (fullyPermitted atStart : Bool) := fullyPermitted || atStart
abbrev ruling (p : Person) : Option Bool := if p = «abaye» then some true else if p = «rava» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["לרב", "חסדא"]) else
  if p = «abaye» then decide ((words.drop 35).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 38).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 3 = ["דהותרה", "היא", "בציבור"]) ∧
    (overrides true s = true ∧ (overrides false s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 6 = ["אביי", "אמר", "חייב", "רבא", "אמר", "פטור"]) ∧
    (ruling «abaye» = some true ∧ ruling «rava» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtinguishingCoalPan
