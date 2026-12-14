import VerifiedTalmud.Catalog
/-! 37b:15. A true flag marks food changed from its natural state by cooking. This is the derivation Rabbi Ḥiyya bar Abba reports from Rabbi Yoḥanan. The verse joins food and water. The model compares two foods by the single criterion of change. -/
namespace Talmud.UnchangedLikeWater
open Catalog

def words : List String := ["והשלקות:", "מנהני", "מילי", "א\"ר", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "אמר", "קרא", "(דברים", "ב,", "כח)", "אוכל", "בכסף", "תשבירני", "ואכלתי", "ומים", "בכסף", "תתן", "לי", "ושתיתי", "כמים", "מה", "מים", "שלא", "נשתנו", "אף", "אוכל", "שלא", "נשתנה"]

abbrev permitted (changed : Bool) := !changed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 8 = ["מה", "מים", "שלא", "נשתנו", "אף", "אוכל", "שלא", "נשתנה"]) ∧
    (permitted c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 3 = ["אוכל", "בכסף", "תשבירני"]) ∧
    (permitted a = permitted b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnchangedLikeWater
