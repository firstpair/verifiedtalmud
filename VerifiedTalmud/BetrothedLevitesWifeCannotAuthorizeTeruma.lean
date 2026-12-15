import VerifiedTalmud.Catalog
/-! 86a:8–9. The flags mark the wife of a Levite and her being fully married rather than betrothed. The mishna is set according to Rabbi Meir; Rav Sheshet reads “may not partake” as “may not give permission to separate teruma of the tithe”, which a betrothed woman cannot do. With the same flags: “you and your household” teaches that a married Israelite woman, the wife of a Levite, may give permission to separate teruma of the tithe. -/
namespace Talmud.BetrothedLevitesWifeCannotAuthorizeTeruma
open Catalog

def paragraph8 : List String := ["במאי", "אוקימתא", "כר'", "מאיר", "אימא", "סיפא", "בת", "לוי", "מאורסת", "לכהן", "ובת", "כהן", "ללוי", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר", "הכא", "מאי", "זרות", "איכא", "אמר", "רב", "ששת", "מאי", "אינה", "אוכלת", "דקתני", "אינה", "נותנת", "רשות", "לתרום"]
def paragraph9 : List String := ["מכלל", "דנשואה", "נותנת", "רשות", "אין", "והתניא", "(במדבר", "יח,", "לא)", "ואכלתם", "אותו", "בכל", "מקום", "אתם", "וביתכם", "לימד", "על", "נשואה", "בת", "ישראל", "שנותנת", "רשות", "לתרום"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayAuthorize (wifeOfLevite married : Bool) := wifeOfLevite && married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["כר'", "מאיר"]) else
  if p = «rav-sheshet» then decide ((words.drop 24).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (w m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 8 = ["מאי", "אינה", "אוכלת", "דקתני", "אינה", "נותנת", "רשות", "לתרום"]) ∧
    (mayAuthorize w false = false ∧ mayAuthorize false m = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 49).take 8 = ["לימד", "על", "נשואה", "בת", "ישראל", "שנותנת", "רשות", "לתרום"]) ∧
    (mayAuthorize true true = true ∧ mayAuthorize false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BetrothedLevitesWifeCannotAuthorizeTeruma
