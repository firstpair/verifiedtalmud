import VerifiedTalmud.Catalog
/-! 106a:13. A zav needs immersion, so the verse cannot mean the zav himself, as Rava says to Rav Naḥman. Of another person, who is impure if he did not rinse his hands. The flags record that he rinsed and that he immersed. -/
namespace Talmud.RinsingHandsAndTheZav
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "מאי", "משמע", "דכתיב", "וידיו", "לא", "שטף", "במים", "הא", "שטף", "טהור", "הא", "טבילה", "בעי", "אלא", "הכי", "קאמר", "ואחר", "שלא", "שטף", "טמא"]

abbrev pure (zav rinsed immersed : Bool) := if zav then immersed else rinsed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["ליה", "רבא", "לרב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 6 = ["הא", "שטף", "טהור", "הא", "טבילה", "בעי"]) ∧
    (pure true true false = false ∧ pure true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 4 = ["ואחר", "שלא", "שטף", "טמא"]) ∧
    (pure false r i = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.RinsingHandsAndTheZav
