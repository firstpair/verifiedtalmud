import VerifiedTalmud.Catalog
/-! 40b:5. The baraita’s inclusion of the Yom Kippur bull from the phrase “with the bull” is the statement of Rabbi (Yehuda HaNasi). The flag marks the Yom Kippur bull. The baraita is taught in accordance with Rav Pappa. The flag marks that a supporting baraita exists. -/
namespace Talmud.YomKippurBullIncludedByRabbi
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "פפא", "ועשה", "כאשר", "עשה", "מה", "ת\"ל", "לפר", "לרבות", "פר", "יום", "הכפורים", "לכל", "מה", "שאמור", "בענין", "דברי", "רבי"]

abbrev includes (p : Person) (yomKippurBull : Bool) : Bool := decide (p = «rabi») && yomKippurBull
abbrev supportedBy (p : Person) (baraita : Bool) : Bool := decide (p = «rav-pappa») && baraita

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["דרב", "פפא"]) else
  if p = «rabi» then decide ((words.drop 18).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 10 = ["לרבות", "פר", "יום", "הכפורים", "לכל", "מה", "שאמור", "בענין", "דברי", "רבי"]) ∧
    (includes «rabi» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["תניא", "כוותיה", "דרב", "פפא"]) ∧
    (supportedBy «rav-pappa» t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YomKippurBullIncludedByRabbi
