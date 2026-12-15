import VerifiedTalmud.Catalog
/-! 76b:10–11. Version 0: the tanna said full wages and Rav cited his uncle that he would give only an idle laborer’s wage. The numbers 10 and 4 stand for a full and an idle wage. Version 1: the tanna said an idle laborer’s wage and Rav’s uncle would give nothing at all. The uncle, Rabbi Ḥiyya, is not named in the Hebrew and is left unnamed. -/
namespace Talmud.IdleWagesBeforeRav
open Catalog

def paragraph10 : List String := ["תני", "תנא", "קמיה", "דרב", "נותן", "להם", "שכרן", "משלם", "אמר", "ליה", "חביבי", "אמר", "אילו", "אנא", "הואי", "לא", "הוה", "יהיבנא", "להן", "אלא", "כפועל", "בטל", "ואת", "אמרת", "נותן", "להם", "שכרן", "משלם", "והא", "עלה", "קתני", "אינו", "דומה", "הבא", "טעון", "להבא", "ריקן", "עושה", "מלאכה", "ליושב", "ובטל", "לא", "סיימוה", "קמיה"]
def paragraph11 : List String := ["איכא", "דאמרי", "סיימוה", "קמיה", "והכי", "קאמר", "חביבי", "אמר", "אי", "הואי", "אנא", "לא", "הוה", "יהיבנא", "ליה", "כלל", "ואת", "אמרת", "כפועל", "בטל", "אלא", "קשיא", "הך"]

def words : List String := paragraph10 ++ paragraph11
abbrev wage (version full idle : Nat) : Nat := if version = 0 then idle else if version = 1 then 0 else full

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["לא", "הוה", "יהיבנא", "להן", "אלא", "כפועל", "בטל"]) ∧
    (wage 0 10 4 = 4 ∧ wage 2 10 4 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 55).take 5 = ["לא", "הוה", "יהיבנא", "ליה", "כלל"]) ∧
    (wage 1 10 4 = 0 ∧ wage 1 10 4 < wage 0 10 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdleWagesBeforeRav
