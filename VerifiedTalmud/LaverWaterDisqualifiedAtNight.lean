import VerifiedTalmud.Catalog
/-! 21a:6–7. The first flag marks water used for rites that permit the offering, such as its blood, and the second Rav Ḥisda’s view. For limbs, like limbs, it lasts until dawn. Even for rites that permit the offering the water is disqualified only at dawn. Rabbi Yoḥanan holds sunk water is not disqualified at all. -/
namespace Talmud.LaverWaterDisqualifiedAtNight
open Catalog

def paragraph6 : List String := ["אמר", "רבי", "חייא", "בר", "יוסף", "מי", "כיור", "נפסלין", "למתירין", "כמתירין", "לאברים", "כאברים"]
def paragraph7 : List String := ["רב", "חסדא", "אמר", "אף", "למתירין", "אין", "נפסלין", "אלא", "בעמוד", "השחר", "כאברין", "ורבי", "יוחנן", "אמר", "כיור", "כיון", "ששקעו", "שוב", "אין", "מעלהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev unfitAtSunset (forPermitters hisda : Bool) := forPermitters && !hisda

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 2).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 7 = ["מי", "כיור", "נפסלין", "למתירין", "כמתירין", "לאברים", "כאברים"]) ∧
    (unfitAtSunset p h = true ↔ p = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["אף", "למתירין", "אין", "נפסלין", "אלא", "בעמוד", "השחר"]) ∧
    (unfitAtSunset p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LaverWaterDisqualifiedAtNight
