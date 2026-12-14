import VerifiedTalmud.Catalog
/-! 59a:16–17. Flesh under the tail running like warp and woof marks a kosher animal, except the wild donkey; it is a tradition that no other such species exists. Where to check was said by Abaye or, some say, Rav Ḥisda. The first flag marks woven flesh, the second the wild donkey. Kind 0 is a domesticated animal, 1 an undomesticated animal, 2 a bird. An undomesticated animal is included in the domesticated animal for the signs, so the Gemara asks why it needs its own; Rabbi Zeira answers. -/
namespace Talmud.NoOtherBeastLikeTheWildDonkey
open Catalog

def paragraph16 : List String := ["לאו", "אמרת", "איכא", "ערוד", "איכא", "נמי", "מינא", "אחרינא", "דדמיא", "לערוד", "גמירי", "דליכא", "והיכא", "בודק", "אמר", "אביי", "ואיתימא", "רב", "חסדא", "בכנפי", "העוקץ:"]
def paragraph17 : List String := ["סימני", "חיה:", "ת\"ר", "אלו", "הן", "סימני", "חיה", "חיה", "בכלל", "בהמה", "היא", "לסימנין", "אמר", "רבי", "זירא"]

def words : List String := paragraph16 ++ paragraph17
abbrev kosherByFlesh (wovenFlesh isWildDonkey : Bool) : Bool := wovenFlesh && !isWildDonkey
abbrev includedInBehema (kind : Nat) : Bool := decide (kind ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 2 = ["אמר", "אביי"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 3 = ["ואיתימא", "רב", "חסדא"]) else
  if p = «rav-zera» then decide ((words.drop 33).take 3 = ["אמר", "רבי", "זירא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 2 = ["גמירי", "דליכא"]) ∧
    (kosherByFlesh true false = true ∧ kosherByFlesh w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 28).take 5 = ["חיה", "בכלל", "בהמה", "היא", "לסימנין"]) ∧
    (includedInBehema 1 = true ∧ includedInBehema 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoOtherBeastLikeTheWildDonkey
