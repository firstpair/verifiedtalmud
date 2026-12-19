import VerifiedTalmud.Catalog
/-! 15a:17. Rav gives water sales in the valley of Aravot as the example of the limited livelihood permitted in 15a:16. For the stricter ban in the supporting baraita, solitary study is permitted and teaching others is excluded. This underlies the inference for the lesser ban. -/
namespace Talmud.WaterSellerOfAravot
open Catalog

def words : List String := ["ואמר", "רב", "זבוני", "מיא", "בפקתא", "דערבות", "שמע", "מינה"]

def context15ap16 : List String := ["מוחרם", "לא", "שונה", "ולא", "שונין", "לו", "לא", "נשכר", "ולא", "נשכרין", "לו", "אבל", "שונה", "הוא", "לעצמו", "שלא", "יפסיק", "את", "למודו", "ועושה", "לו", "חנות", "קטנה", "בשביל", "פרנסתו"]
inductive Activity where
  | studyAlone | teachOthers | waterStall
  deriving DecidableEq
def allowed : Activity → Bool
  | .teachOthers => false
  | _ => true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["ואמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 2).take 4 = ["זבוני", "מיא", "בפקתא", "דערבות"]) ∧
    ((context15ap16.drop 11).take 14 = ["אבל", "שונה", "הוא", "לעצמו", "שלא", "יפסיק", "את", "למודו", "ועושה", "לו", "חנות", "קטנה", "בשביל", "פרנסתו"] ∧ (allowed .waterStall = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Activity) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 2 = ["שמע", "מינה"]) ∧
    ((context15ap16.drop 11).take 14 = ["אבל", "שונה", "הוא", "לעצמו", "שלא", "יפסיק", "את", "למודו", "ועושה", "לו", "חנות", "קטנה", "בשביל", "פרנסתו"] ∧ (allowed a = false ↔ a = .teachOthers)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WaterSellerOfAravot
