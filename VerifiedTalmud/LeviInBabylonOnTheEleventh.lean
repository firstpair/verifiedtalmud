import VerifiedTalmud.Catalog
/-! 21a:1–2. The number counts short months, the flag that they are consecutive. Two consecutive short months are noticed, so people would know. The number is the length of Elul; the result is the day of Tishrei that is Yom Kippur. With a full Elul there, the Babylonians’ eleventh was the great day of the West, so the eleventh would be Yom Kippur. Levi is taken to be the catalog’s Levi b. Sisi. -/
namespace Talmud.LeviInBabylonOnTheEleventh
open Catalog

def paragraph1 : List String := ["תרי", "ירחי", "חסירי", "קלא", "אית", "להו"]
def paragraph2 : List String := ["לוי", "אקלע", "לבבל", "בחדסר", "בתשרי", "אמר", "בסים", "תבשילא", "דבבלאי", "ביומא", "רבה", "דמערבא", "אמרי", "ליה", "אסהיד", "אמר", "להו", "לא", "שמעתי", "מפי", "ב\"ד", "מקודש"]

def words : List String := paragraph1 ++ paragraph2
abbrev known (shortMonths : Nat) (consecutive : Bool) : Bool := consecutive && decide (shortMonths ≥ 2)
abbrev yomKippurDate (elulDays : Nat) : Nat := elulDays - 19

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 6).take 3 = ["לוי", "אקלע", "לבבל"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 6 = ["תרי", "ירחי", "חסירי", "קלא", "אית", "להו"]) ∧
    (known 2 true = true ∧ known 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 6).take 5 = ["לוי", "אקלע", "לבבל", "בחדסר", "בתשרי"]) ∧
    (yomKippurDate 30 = 11 ∧ yomKippurDate 29 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviInBabylonOnTheEleventh
