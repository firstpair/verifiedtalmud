import VerifiedTalmud.Catalog
/-! 90a:1–2. The flags mark consecration, the onset of the prohibition of leaven, and emancipation. Any one of them abrogates the lien. No: everyone accepts Rava’s rule; consecration abrogates a lien, and with none of the three the lien stays. -/
namespace Talmud.ConsecrationLeavenAndFreedom
open Catalog

def paragraph1 : List String := ["הקדש", "חמץ", "ושחרור", "מפקיעין", "מידי", "שיעבוד"]
def paragraph2 : List String := ["לימא", "דרבא", "תנאי", "היא", "לא", "דכולי", "עלמא", "אית", "להו", "דרבא", "והכא", "אלמוה", "רבנן", "לשיעבודא", "דבעל"]

def words : List String := paragraph1 ++ paragraph2
abbrev abrogates (consecration leaven freedom : Bool) : Bool := consecration || leaven || freedom

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["דרבא"]) else
  false

theorem textualCase (c l f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["הקדש", "חמץ", "ושחרור", "מפקיעין", "מידי", "שיעבוד"]) ∧
    (abrogates c l f = true ↔ c = true ∨ l = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["לא", "דכולי", "עלמא", "אית", "להו", "דרבא"]) ∧
    (abrogates true false false = true ∧ abrogates false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecrationLeavenAndFreedom
