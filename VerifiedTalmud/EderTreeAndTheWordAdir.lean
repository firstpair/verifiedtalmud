import VerifiedTalmud.Catalog
/-! 15b:19. Rabbi Yoḥanan cites Rabbi Eliezer son of Rabbi Shimon, using the Eliezer spelling listed for Elazar son of Shimon. This is a reported saying about preserving property. Inserting a yod before the final resh in eder gives adir. The comparison concerns the words and does not test the efficacy of planting. -/
namespace Talmud.EderTreeAndTheWordAdir
open Catalog

def words : List String := ["ואמר", "רבי", "יוחנן", "משום", "רבי", "אליעזר", "בר'", "שמעון", "הרוצה", "שיתקיימו", "נכסיו", "יטע", "בהן", "אדר", "שנאמר", "(תהלים", "צג,", "ד)", "אדיר", "במרום", "ה'"]

abbrev chain : Person × Person := («rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»)
abbrev inserted := "אד" ++ "י" ++ "ר"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 4).take 4 = ["רבי", "אליעזר", "בר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 8).take 6 = ["הרוצה", "שיתקיימו", "נכסיו", "יטע", "בהן", "אדר"]) ∧
    (chain = («rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon») ∧ words.contains "אדר" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 18).take 3 = ["אדיר", "במרום", "ה'"]) ∧
    ("אד" ++ "ר" = "אדר" ∧ inserted = "אדיר" ∧ words.contains inserted = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EderTreeAndTheWordAdir
