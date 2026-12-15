import VerifiedTalmud.Catalog
/-! 51b:13–14. The first flag marks an adornment, the second money in a tied purse hung on its neck. The school of Rabbi Yannai says the mishna speaks of such a purse, which is no adornment. The first flag marks an adornment, the second a basin overturned on the idol’s head. Rav Pappa says the vessel is such a basin, which is no adornment, so it is permitted. -/
namespace Talmud.PurseAroundTheIdolsNeck
open Catalog

def paragraph13 : List String := ["מעות", "דבר", "של", "נוי", "הוא", "אמרי", "דבי", "ר'", "ינאי", "בכיס", "קשור", "ותלוי", "לו", "בצוארו"]
def paragraph14 : List String := ["כסות", "דבר", "של", "נוי", "הוא", "אמרי", "דבי", "ר'", "ינאי", "בכסות", "מקופלת", "ומונחת", "לו", "על", "ראשו", "כלי", "דבר", "של", "נוי", "הוא", "אמר", "רב", "פפא", "דסחיפא", "ליה", "משכילתא", "ארישיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev moneyPermitted (decorative inTiedPurse : Bool) : Bool := !decorative || inTiedPurse
abbrev vesselPermitted (decorative overturnedOnHead : Bool) : Bool := !decorative || overturnedOnHead

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 35).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 5 = ["בכיס", "קשור", "ותלוי", "לו", "בצוארו"]) ∧
    (moneyPermitted d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 37).take 4 = ["דסחיפא", "ליה", "משכילתא", "ארישיה"]) ∧
    (vesselPermitted d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PurseAroundTheIdolsNeck
