import VerifiedTalmud.Catalog
/-! 52b:9. Model the objection to ignoring developing fruit once its sheath protects it. This tests an analogy between orla and the seventh year. Compare a test based on ripeness alone with one also recognizing protective function. Leave the palm cutting question open. -/
namespace Talmud.DateSheathsAndUnripeFruit
open Catalog

def words : List String := ["ר'", "אילעאי", "קץ", "כפנייתא", "דשביעית", "היכי", "עביד", "הכי", "לאכלה", "אמר", "רחמנא", "ולא", "להפסד", "וכי", "תימא", "הני", "מילי", "היכא", "דנחית", "לפירא", "אבל", "היכא", "דלא", "נחית", "לפירא", "לא", "והאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "הני", "מתחלי", "דערלה", "אסירי", "הואיל", "ונעשו", "שומר", "לפירי"]

abbrev objection (ripe guards : Bool) := !ripe && guards

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 30).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (r g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 8).take 5 = ["לאכלה", "אמר", "רחמנא", "ולא", "להפסד"] ∧
     (words.drop 33).take 8 = ["הני", "מתחלי", "דערלה", "אסירי", "הואיל", "ונעשו", "שומר", "לפירי"]) ∧
    (objection r g = true ↔ r = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem consequence (r g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 26).take 7 = ["והאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"] ∧
     (words.drop 37).take 4 = ["הואיל", "ונעשו", "שומר", "לפירי"]) ∧
    ((r || g) ≠ r ↔ objection r g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.DateSheathsAndUnripeFruit
