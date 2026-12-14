import VerifiedTalmud.Catalog
/-! 12a:11–12. A true flag stands for Rabbi Yose’s opinion, which calls it full theft. The first opinion grounds it in the ways of peace. The second flag marks biblical force. Rav Ḥisda reads “full theft” as rabbinic and still enforceable in court. -/
namespace Talmud.MinorsFindAndTheft
open Catalog

def paragraph11 : List String := ["וסבר", "רבי", "יוסי", "קטן", "אית", "ליה", "זכייה", "מדאורייתא", "והתנן", "מציאת", "חרש", "שוטה", "וקטן", "יש", "בהן", "משום", "גזל", "מפני", "דרכי", "שלום", "רבי", "יוסי", "אומר", "גזל", "גמור"]
def paragraph12 : List String := ["ואמר", "רב", "חסדא", "גזל", "גמור", "מדבריהן", "נפקא", "מינה", "להוציאה", "בדיינין"]

def words : List String := paragraph11 ++ paragraph12
abbrev fullTheft (yose : Bool) := yose
abbrev courtRecovers (full _biblical : Bool) := full

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["וסבר", "רבי", "יוסי"]) else
  if p = «rav-chisda» then decide ((words.drop 26).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 12 = ["יש", "בהן", "משום", "גזל", "מפני", "דרכי", "שלום", "רבי", "יוסי", "אומר", "גזל", "גמור"]) ∧
    (fullTheft a ≠ fullTheft b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 28).take 7 = ["גזל", "גמור", "מדבריהן", "נפקא", "מינה", "להוציאה", "בדיינין"]) ∧
    (courtRecovers true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MinorsFindAndTheft
