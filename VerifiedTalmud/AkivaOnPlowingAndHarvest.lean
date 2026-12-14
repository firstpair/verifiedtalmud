import VerifiedTalmud.Catalog
/-! 8b:3. Years of the cycle are numbered, 7 being the Sabbatical Year. The flag marks plowing in the sixth year that benefits the crop of the seventh. Produce that grew in the Sabbatical Year remains prohibited when harvested in the year after it, numbered 8. -/
namespace Talmud.AkivaOnPlowingAndHarvest
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אהא", "(שמות", "לד,", "כא)", "בחריש", "ובקציר", "תשבות", "ר\"ע", "אומר", "אינו", "צ\"ל", "חריש", "של", "שביעית", "וקציר", "של", "שביעית", "שהרי", "כבר", "נאמר", "(ויקרא", "כה,", "ד)", "שדך", "לא", "תזרע", "וכרמך", "לא", "תזמור", "אלא", "אפילו", "חריש", "של", "ערב", "שביעית", "שנכנס", "לשביעית", "וקציר", "של", "שביעית", "שיצא", "למוצאי", "שביעית"]

abbrev plowingForbidden (year : Nat) (benefitsSeventh : Bool) : Bool := year == 7 || (year == 6 && benefitsSeventh)
abbrev harvestForbidden (grewInSeventh : Bool) (harvestYear : Nat) : Bool := grewInSeventh && (harvestYear == 7 || harvestYear == 8)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 33).take 7 = ["אפילו", "חריש", "של", "ערב", "שביעית", "שנכנס", "לשביעית"]) ∧
    (plowingForbidden 7 b = true ∧ plowingForbidden 6 true = true ∧ plowingForbidden 6 false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 40).take 6 = ["וקציר", "של", "שביעית", "שיצא", "למוצאי", "שביעית"]) ∧
    (harvestForbidden true 8 = true ∧ harvestForbidden false 8 = false ∧ harvestForbidden true 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaOnPlowingAndHarvest
