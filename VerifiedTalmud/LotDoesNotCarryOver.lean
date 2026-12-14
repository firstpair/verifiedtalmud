import VerifiedTalmud.Catalog
/-! 65b:4–6. A true second flag marks the goat, chosen by lot; the bull is covered by a decree on account of the goat. That reason, a sin offering whose owner died, applies directly to the bull and reaches the goat by decree, the reverse of Rabbi Zeira’s. -/
namespace Talmud.LotDoesNotCarryOver
open Catalog

def paragraph4 : List String := ["אלא", "אמר", "רבי", "זירא", "לפי", "שאין", "הגורל", "קובע", "משנה", "לחברתה", "ונייתי", "ונגריל", "גזירה", "שמא", "יאמרו", "הגורל", "קובע", "משנה", "לחברתה"]
def paragraph5 : List String := ["הא", "תינח", "שעיר", "פר", "מאי", "איכא", "למימר", "גזירה", "פר", "אטו", "שעיר", "ומשום", "גזירה", "ימותו"]
def paragraph6 : List String := ["אמרוה", "רבנן", "קמיה", "דאביי", "גזירה", "משום", "חטאת", "שמתו", "בעלי'", "הא", "תינח", "פר", "שעיר", "מאי", "איכא", "למימר", "גזירה", "שעיר", "אטו", "פר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev direct (zeiraReason goat : Bool) := if zeiraReason then goat else !goat

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 36).take 1 = ["דאביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["לפי", "שאין", "הגורל", "קובע", "משנה", "לחברתה"]) ∧
    (direct true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 49).take 4 = ["גזירה", "שעיר", "אטו", "פר"]) ∧
    (direct false g = !(direct true g)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LotDoesNotCarryOver
