import VerifiedTalmud.Catalog
/-! 153b:6. The flags mark that a rainy season has passed and that it is now summer. Rava says the ruling taught applies only where no rainy season has passed; then in the rainy season the field is not a private domain. Once the rainy season has passed over the field it counts as a private domain both ways, whatever the season now is; the model assumes the mishna’s rule that fields are private in summer and public in the rainy season. -/
namespace Talmud.RainySeasonMakesFieldsPrivate
open Catalog

def words : List String := ["אמר", "רבא", "לא", "שנו", "אלא", "שלא", "עברו", "עליו", "ימות", "הגשמים", "אבל", "עברו", "עליו", "ימות", "הגשמים", "רשות", "היחיד", "לכאן", "ולכאן:"]

abbrev privateDomain (rainyPassed summer : Bool) : Bool := rainyPassed || summer

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "לא", "שנו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["לא", "שנו", "אלא", "שלא", "עברו", "עליו", "ימות", "הגשמים"]) ∧
    (privateDomain false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["רשות", "היחיד", "לכאן", "ולכאן:"]) ∧
    (privateDomain true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RainySeasonMakesFieldsPrivate
