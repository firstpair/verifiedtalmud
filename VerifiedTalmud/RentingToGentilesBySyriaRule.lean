import VerifiedTalmud.Catalog
/-! 21a:1–2. Regions are numbered 0 for Eretz Yisrael, 1 for Syria and 2 for outside the land. In Syria houses may be sold but fields not; outside the land both may be sold. Rabbi Meir’s view on houses outside the land is stated in the same paragraph. The first flag marks renting as a residence, into which he will bring idols; the second a bathhouse, which is called by the owner’s name. -/
namespace Talmud.RentingToGentilesBySyriaRule
open Catalog

def paragraph1 : List String := ["משכירין", "להם", "בתים", "אבל", "לא", "שדות", "ובחו\"ל", "מוכרין", "להם", "בתים", "ומשכירין", "שדות", "דברי", "רבי", "מאיר", "רבי", "יוסי", "אומר", "בארץ", "ישראל", "משכירין", "להם", "בתים", "אבל", "לא", "שדות", "ובסוריא", "מוכרין", "בתים", "ומשכירין", "שדות", "ובחוץ", "לארץ", "מוכרין", "אלו", "ואלו"]
def paragraph2 : List String := ["אף", "במקום", "שאמרו", "להשכיר", "לא", "לבית", "דירה", "אמרו", "מפני", "שהוא", "מכניס", "לתוכו", "עבודת", "כוכבים", "שנאמר", "(דברים", "ז,", "כו)", "לא", "תביא", "תועבה", "אל", "ביתך", "ובכל", "מקום", "לא", "ישכיר", "לו", "את", "המרחץ", "מפני", "שהוא", "נקרא", "על", "שמו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev yoseMaySell (region : Nat) (field : Bool) : Bool := region ≥ 2 || (region = 1 && !field)
abbrev mayRentFor (residence bathhouse : Bool) := !residence && !bathhouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 4 = ["רבי", "יוסי", "אומר", "בארץ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 5 = ["ובסוריא", "מוכרין", "בתים", "ומשכירין", "שדות"]) ∧
    (yoseMaySell 1 false = true ∧ yoseMaySell 1 true = false ∧ yoseMaySell 2 true = true ∧ yoseMaySell 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 40).take 4 = ["לא", "לבית", "דירה", "אמרו"]) ∧
    (mayRentFor true b = false ∧ mayRentFor r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.RentingToGentilesBySyriaRule
