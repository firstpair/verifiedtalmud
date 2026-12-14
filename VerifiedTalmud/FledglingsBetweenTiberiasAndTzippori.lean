import VerifiedTalmud.Catalog
/-! 24b:11. The flags mark a find without an identifying sign and a place where finders are presumed to keep what they find. Rabbi Asi, or Rabbi Yoḥanan, or the study hall told him: take it for yourself. The flags mark a find without a sign and an owner who has given it up. He too was told to take it for himself. -/
namespace Talmud.FledglingsBetweenTiberiasAndTzippori
open Catalog

def words : List String := ["רבי", "אמי", "אשכח", "פרגיות", "שחוטות", "בין", "טבריא", "לציפורי", "אתא", "לקמיה", "דר'", "אסי", "ואמרי", "לה", "לקמיה", "דר'", "יוחנן", "ואמרי", "לה", "בי", "מדרשא", "ואמרו", "ליה", "זיל", "שקול", "לנפשך", "רבי", "יצחק", "נפחא", "אשכח", "קיבורא", "דאזלי", "ביה", "אזלויי", "אתא", "לקמיה", "דר'", "יוחנן", "ואמרי", "לה", "בבי", "מדרשא", "ואמרו", "ליה", "זיל", "שקול", "לנפשך:"]

abbrev mayKeep (noSign mostlyAbandoned : Bool) := noSign && mostlyAbandoned
abbrev keepSkein (noSign ownerDespaired : Bool) := noSign && ownerDespaired

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["רבי", "אמי", "אשכח"]) else
  if p = «rabbi-assi» then decide ((words.drop 11).take 2 = ["אסי", "ואמרי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["יוחנן", "ואמרי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 26).take 3 = ["רבי", "יצחק", "נפחא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 3).take 5 = ["פרגיות", "שחוטות", "בין", "טבריא", "לציפורי"]) ∧
    (mayKeep true true = true ∧ mayKeep false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 30).take 4 = ["קיבורא", "דאזלי", "ביה", "אזלויי"]) ∧
    (keepSkein true true = true ∧ keepSkein n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FledglingsBetweenTiberiasAndTzippori
