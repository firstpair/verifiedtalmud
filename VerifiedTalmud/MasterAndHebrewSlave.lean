import VerifiedTalmud.Catalog
/-! 20a:15–16. Count bread, wine and bedding. The first flag marks the laws of redemption. The second marks the suggestion, raised from the teaching of Rabbi Yosei son of Rabbi Ḥanina. -/
namespace Talmud.MasterAndHebrewSlave
open Catalog

def paragraph15 : List String := ["שלא", "תהא", "אתה", "אוכל", "פת", "נקיה", "והוא", "אוכל", "פת", "קיבר", "אתה", "שותה", "יין", "ישן", "והוא", "שותה", "יין", "חדש", "אתה", "ישן", "על", "גבי", "מוכים", "והוא", "ישן", "על", "גבי", "התבן", "מכאן", "אמרו", "כל", "הקונה", "עבד", "עברי", "כקונה", "אדון", "לעצמו"]
def paragraph16 : List String := ["ואימא", "הני", "מילי", "לענין", "אכילה", "ושתיה", "כי", "היכי", "דלא", "ליצטער", "ליה", "הא", "לענין", "פדיון", "נחמיר", "עליה", "מדרבי", "יוסי", "בר'", "חנינא", "דתניא", "רבי", "יוסי", "ברבי", "חנינא", "אומר", "בא", "וראה", "כמה", "קשה", "אבקה", "של", "שביעית"]

def words : List String := paragraph15 ++ paragraph16
abbrev strictOnRedemption (redemption suggestion : Bool) := redemption && suggestion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 58).take 5 = ["רבי", "יוסי", "ברבי", "חנינא", "אומר"]) else
  false

theorem textualCase (b w s : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 2 = ["פת", "נקיה"] ∧
     (words.drop 12).take 2 = ["יין", "ישן"] ∧
     (words.drop 20).take 3 = ["על", "גבי", "מוכים"]) ∧
    (b = 1 → w = 1 → s = 1 → b + w + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 48).take 5 = ["הא", "לענין", "פדיון", "נחמיר", "עליה"]) ∧
    (strictOnRedemption r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.MasterAndHebrewSlave
