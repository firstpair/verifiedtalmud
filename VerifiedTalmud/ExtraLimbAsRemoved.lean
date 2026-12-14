import VerifiedTalmud.Catalog
/-! 58b:4. Assume four legs normally. Treating the extra limb as removed is read as leaving one fewer than normal, matching the case of a missing leg. The flags record a hind leg and a missing or extra limb. A foreleg is only a blemish in his reading. -/
namespace Talmud.ExtraLimbAsRemoved
open Catalog

def words : List String := ["תנן", "התם", "בהמה", "בעלת", "ה'", "רגלים", "או", "שאין", "לה", "אלא", "שלש", "ה\"ז", "מום", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "שחסר", "ויתר", "ביד", "אבל", "חסר", "ויתר", "ברגל", "טרפה", "נמי", "הויא", "מאי", "טעמא", "כל", "יתר", "כנטול", "דמי"]

abbrev tereifa (hind changed : Bool) := hind && changed

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 15).take 1 = ["הונא"]) else
  false

theorem textualCase (n extra eff : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 31).take 4 = ["כל", "יתר", "כנטול", "דמי"]) ∧
    (n = 4 → extra = n + 1 → eff = n - 1 → eff = 3 ∧ eff < extra) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 7 = ["אבל", "חסר", "ויתר", "ברגל", "טרפה", "נמי", "הויא"]) ∧
    (tereifa h c = true ↔ h = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.ExtraLimbAsRemoved
