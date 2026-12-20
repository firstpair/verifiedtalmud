import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75b:12–13. Number the animal itself zero. Compare extension through all generations in Adda’s objection with limiting this permission to the original animal in the construal of Yoḥanan’s statement. Ashi reads Yoḥanan as interpreting Shimon Shezuri. Hold that limited interpretation fixed and vary personal endorsement independently. The comparison concerns attribution. -/
namespace Talmud.AddaBarHavuAndTheDescendants
open Catalog

def paragraph12 : List String := ["אדא", "בר", "חבו", "הוה", "ליה", "בן", "פקועה", "דנפל", "דובא", "עליה", "אתא", "לקמיה", "דרב", "אשי", "א\"ל", "זיל", "שחטיה", "א\"ל", "האמר", "זעירי", "אמר", "ר'", "חנינא", "הלכה", "כר\"ש", "שזורי", "וכן", "היה", "ר\"ש", "שזורי", "מתיר", "בבנו", "ובן", "בנו", "עד", "סוף", "כל", "הדורות", "ואפילו", "ר'", "יוחנן", "לא", "קאמר", "אלא", "בנו", "אבל", "איהו", "לא"]
def paragraph13 : List String := ["אמר", "ליה", "רבי", "יוחנן", "לדברי", "ר\"ש", "שזורי", "קאמר"]
def words : List String := paragraph12 ++ paragraph13

abbrev allowed (allGenerations : Bool) (generation : Nat) := allGenerations = true ∨ generation = 0

def inPassage (p : Person) : Bool :=
  if p = «adda-bar-havu» then decide ((words.drop 0).take 3 = ["אדא", "בר", "חבו"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["דרב", "אשי"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 28).take 2 = ["ר\"ש", "שזורי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 2 = ["רבי", "יוחנן"]) else
  false

theorem scopeOfTheClaim (n : Nat) :
    (inPassage «adda-bar-havu» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אדא", "בר", "חבו"] ∧
     (words.drop 26).take 12 = ["וכן", "היה", "ר\"ש", "שזורי", "מתיר", "בבנו", "ובן", "בנו", "עד", "סוף", "כל", "הדורות"] ∧
     (words.drop 50).take 6 = ["רבי", "יוחנן", "לדברי", "ר\"ש", "שזורי", "קאמר"]) ∧
    ((allowed true n ∧ ¬ allowed false n) ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [allowed] <;> omega

theorem whoEndorsesIt (endorses : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «adda-bar-havu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 10).take 7 = ["אתא", "לקמיה", "דרב", "אשי", "א\"ל", "זיל", "שחטיה"] ∧
     (words.drop 48).take 8 = ["אמר", "ליה", "רבי", "יוחנן", "לדברי", "ר\"ש", "שזורי", "קאמר"]) ∧
    (allowed false 0 ∧ ((endorses = true ∧ allowed false 0) ↔ endorses = true)) := by
  refine ⟨by decide, ?_⟩
  cases endorses <;> decide

end Talmud.AddaBarHavuAndTheDescendants
