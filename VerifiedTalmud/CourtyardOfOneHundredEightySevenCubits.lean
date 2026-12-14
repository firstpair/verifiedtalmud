import VerifiedTalmud.Catalog
/-! 56a:1–2. The courtyard was 187 cubits long and 135 cubits wide, so its area is 25,245 square cubits. Rav Naḥman (taken as Rav Naḥman bar Ya’akov) reports his father: in such an area priests eat offerings of the most sacred order, slaughter offerings of lesser sanctity, and are liable for entering impure. The three flags mark these laws; the area counts as the courtyard only when all three hold. -/
namespace Talmud.CourtyardOfOneHundredEightySevenCubits
open Catalog

def paragraph1 : List String := ["אורך", "מאה", "ושמונים", "ושבע", "על", "רוחב", "מאה", "ושלשים", "וחמש"]
def paragraph2 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "כל", "העזרה", "היתה", "קפ\"ז", "על", "רוחב", "קל\"ה", "אמר", "ליה", "הכי", "אמר", "לי", "אבא", "כגון", "זה", "כהנים", "נכנסין", "לשם", "ואוכלין", "שם", "קדשי", "קדשים", "ושוחטין", "שם", "קדשים", "קלים", "וחייבין", "משום", "טומאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev courtArea : Nat := 187 * 135
abbrev holyArea (eat slaughter impurity : Bool) := eat && slaughter && impurity

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 11).take 3 = ["קמיה", "דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 9 = ["אורך", "מאה", "ושמונים", "ושבע", "על", "רוחב", "מאה", "ושלשים", "וחמש"]) ∧
    (courtArea = 25245) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 6 = ["אמר", "ליה", "הכי", "אמר", "לי", "אבא"]) ∧
    (holyArea a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.CourtyardOfOneHundredEightySevenCubits
