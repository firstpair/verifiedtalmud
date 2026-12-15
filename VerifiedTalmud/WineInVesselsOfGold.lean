import VerifiedTalmud.Catalog
/-! 7a:17–18. The first flag marks earthenware vessels, the second vessels of gold or silver. Wine keeps in plain earthenware; in metal it spoils. It turned sour, as the model gives for a metal vessel. -/
namespace Talmud.WineInVesselsOfGold
open Catalog

def paragraph17 : List String := ["כדאמרה", "ליה", "ברתיה", "דקיסר", "לר'", "יהושע", "בן", "חנניה", "אי", "חכמה", "מפוארה", "בכלי", "מכוער", "אמר", "לה", "אביך", "רמי", "חמרא", "במני", "דפחרא", "אמרה", "ליה", "אלא", "במאי", "נירמי", "אמר", "לה", "אתון", "דחשביתו", "רמו", "במאני", "דהבא", "וכספא"]
def paragraph18 : List String := ["אזלה", "ואמרה", "ליה", "לאבוה", "רמייא", "לחמרא", "במני", "דהבא", "וכספא", "ותקיף", "אתו", "ואמרו", "ליה", "אמר", "לה", "לברתיה", "מאן", "אמר", "לך", "הכי", "אמרה", "ליה", "רבי", "יהושע", "בן", "חנניה", "קריוהו", "אמר", "ליה", "אמאי", "אמרת", "לה", "הכי", "אמר", "ליה", "כי", "היכי", "דאמרה", "לי", "אמרי", "לה", "והא", "איכא", "שפירי", "דגמירי"]

def words : List String := paragraph17 ++ paragraph18
abbrev wineKeeps (earthenware metal : Bool) : Bool := earthenware && !metal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 55).take 4 = ["רבי", "יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 5 = ["אביך", "רמי", "חמרא", "במני", "דפחרא"]) ∧
    (wineKeeps true false = true ∧ wineKeeps e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 6 = ["רמייא", "לחמרא", "במני", "דהבא", "וכספא", "ותקיף"]) ∧
    (wineKeeps false true = false ∧ wineKeeps true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineInVesselsOfGold
