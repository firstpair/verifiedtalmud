import VerifiedTalmud.Catalog
/-! 22a:3. Each flag records whether the speaker understands what he recites. The proverb says the same of both. Rav Naḥman bar Yitzḥak supports Rav Aḥa bar Yaakov’s comparison with the proverb. -/
namespace Talmud.RecitingWithoutUnderstanding
open Catalog

def words : List String := ["רב", "אחא", "בר", "יעקב", "אומר", "הרי", "זה", "מגוש", "אמר", "רב", "נחמן", "בר", "יצחק", "מסתברא", "כרב", "אחא", "בר", "יעקב", "דאמרי", "אינשי", "רטין", "מגושא", "ולא", "ידע", "מאי", "אמר", "תני", "תנא", "ולא", "ידע", "מאי", "אמר"]

abbrev alike (magusKnows reciterKnows : Bool) := magusKnows == reciterKnows

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 10).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 12 = ["רטין", "מגושא", "ולא", "ידע", "מאי", "אמר", "תני", "תנא", "ולא", "ידע", "מאי", "אמר"]) ∧
    (alike a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 5 = ["מסתברא", "כרב", "אחא", "בר", "יעקב"]) ∧
    (alike a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RecitingWithoutUnderstanding
