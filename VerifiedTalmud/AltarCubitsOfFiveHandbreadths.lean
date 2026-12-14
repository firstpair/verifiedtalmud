import VerifiedTalmud.Catalog
/-! 97b:10–12. The base is thirty-two cubits and it is inset one cubit on each side: thirty cubits. Thirty-two cubits of six handbreadths less two insets of five handbreadths on each side leaves twenty-eight cubits and four handbreadths, not twenty-eight cubits; one inset leaves thirty cubits and two handbreadths. -/
namespace Talmud.AltarCubitsOfFiveHandbreadths
open Catalog

def paragraph10 : List String := ["במאי", "אוקימתא", "בכניסה", "ומי", "מצית", "מוקמת", "לה", "בכניסה", "והא", "תנן", "מזבח", "היה", "שלשים", "ושתים", "על", "שלשים", "ושתים", "עלה", "אמה", "וכנס", "אמה", "זהו", "יסוד", "נמצא", "שלשים", "על", "שלשים"]
def paragraph11 : List String := ["שלשים", "ושני", "טפחים", "הוי"]
def paragraph12 : List String := ["ותו", "עלה", "חמש", "וכנס", "אמה", "זהו", "סובב", "נמצא", "עשרים", "ושמונה", "על", "עשרים", "ושמונה", "עשרים", "ושמונה", "וארבע", "טפחים", "הוי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sectionWidth (base insets : Nat) : Nat := base - 2 * insets
abbrev widthInHandbreadths (base fiveHandInsets : Nat) : Nat := base * 6 - 2 * fiveHandInsets * 5

theorem textualCase  :
    ((words.drop 23).take 4 = ["נמצא", "שלשים", "על", "שלשים"]) ∧
    (sectionWidth 32 1 = 30 ∧ sectionWidth 32 2 = 28) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 5 = ["עשרים", "ושמונה", "וארבע", "טפחים", "הוי"]) ∧
    (widthInHandbreadths 32 2 = 28 * 6 + 4 ∧ widthInHandbreadths 32 1 = 30 * 6 + 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AltarCubitsOfFiveHandbreadths
