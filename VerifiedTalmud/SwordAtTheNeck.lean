import VerifiedTalmud.Catalog
/-! 10a:31–32. The first flag records a sharp sword on the neck, the second that one follows the tradition. The word “even” makes the first flag irrelevant. Hezekiah, the speaker, is not named in the cited words. Rabbi Yoḥanan and a second sage whose name stands in parentheses in the text and is therefore not linked. -/
namespace Talmud.SwordAtTheNeck
open Catalog

def paragraph31 : List String := ["כך", "מקובלני", "מבית", "אבי", "אבא", "אפי'", "חרב", "חדה", "מונחת", "על", "צוארו", "של", "אדם", "אל", "ימנע", "עצמו", "מן", "הרחמים"]
def paragraph32 : List String := ["אתמר", "נמי", "רבי", "יוחנן", "ורבי", "(אליעזר)", "דאמרי", "תרוייהו", "אפילו", "חרב", "חדה", "מונחת", "על", "צוארו", "של", "אדם", "אל", "ימנע", "עצמו", "מן", "הרחמים", "שנא'", "(איוב", "יג,", "טו)", "הן", "יקטלני", "לו", "איחל"]

def words : List String := paragraph31 ++ paragraph32
abbrev seeksMercy (swordAtNeck holdsTradition : Bool) := holdsTradition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 3 = ["רבי", "יוחנן", "ורבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 13 = ["אפילו", "חרב", "חדה", "מונחת", "על", "צוארו", "של", "אדם", "אל", "ימנע", "עצמו", "מן", "הרחמים"]) ∧
    (seeksMercy s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (j e : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 5 = ["דאמרי", "תרוייהו", "אפילו", "חרב", "חדה"]) ∧
    (j = 1 → e = 1 → j + e = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SwordAtTheNeck
