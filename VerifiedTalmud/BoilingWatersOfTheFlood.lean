import VerifiedTalmud.Catalog
/-! 12a:3–4. The first flag marks Rabbi Yehoshua’s dating of the flood, the second Rav Ḥisda’s boiling waters. For Rabbi Yehoshua the stars were changed. The same flags. Rav Ḥisda says they sinned with heat and were punished with boiling water, so the waters were changed. -/
namespace Talmud.BoilingWatersOfTheFlood
open Catalog

def paragraph3 : List String := ["בשלמא", "לרבי", "יהושע", "היינו", "דשינה", "אלא", "לר\"א", "מאי", "שינה"]
def paragraph4 : List String := ["כדרב", "חסדא", "דאמר", "רב", "חסדא", "ברותחין", "קלקלו", "וברותחין", "נידונו", "ברותחין", "קלקלו", "בעבירה", "וברותחין", "נידונו", "כתיב", "הכא", "(בראשית", "ח,", "א)", "וישכו", "המים", "וכתיב", "התם", "(אסתר", "ז,", "י)", "וחמת", "המלך", "שככה"]

def words : List String := paragraph3 ++ paragraph4
abbrev changeExplained (yehoshuaView boilingWaters : Bool) := yehoshuaView || boilingWaters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 2 = ["לרבי", "יהושע"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 3 = ["דאמר", "רב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "לרבי", "יהושע", "היינו", "דשינה"]) ∧
    (changeExplained true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 4 = ["ברותחין", "קלקלו", "וברותחין", "נידונו"]) ∧
    (changeExplained false true = true ∧ changeExplained false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BoilingWatersOfTheFlood
