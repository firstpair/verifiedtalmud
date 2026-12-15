import VerifiedTalmud.Catalog
/-! 84a:1–3. The first flag marks a vow phrased generally, the second that it is evident she means the husband. Rav Naḥman holds that in general the husband is not included. The flags are as before. There it is evident that she forbids what is permitted to her, that is her husband, so he is included. -/
namespace Talmud.HusbandIncludedWhenEvident
open Catalog

def paragraph1 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "ובעל", "לאו", "בכלל", "בריות", "הוא", "והתנן", "נטולה", "אני", "מן", "היהודים", "יפר", "חלקו", "ותהא", "משמשתו", "ותהא", "נטולה", "מן", "היהודים"]
def paragraph2 : List String := ["ואי", "אמרת", "בעל", "לאו", "בכלל", "בריות", "הוא", "נדרי", "עינוי", "נפש", "הן", "ויפר", "לה", "לעולם"]
def paragraph3 : List String := ["אימא", "לך", "שאני", "הכא", "דמוכחא", "מלתא", "דעל", "היתרא", "קאסרה", "נפשה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev husbandIncluded (generalVow evident : Bool) : Bool := evident

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["איתיביה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["ובעל", "לאו", "בכלל", "בריות", "הוא"]) ∧
    (husbandIncluded g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 40).take 6 = ["דמוכחא", "מלתא", "דעל", "היתרא", "קאסרה", "נפשה"]) ∧
    (husbandIncluded g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HusbandIncludedWhenEvident
