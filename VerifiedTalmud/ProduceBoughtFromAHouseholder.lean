import VerifiedTalmud.Catalog
/-! 27a:1–2. The first flag marks a purchase from a householder. It applies when the householder’s own slaves threshed the grain, so the coins are known to be his. -/
namespace Talmud.ProduceBoughtFromAHouseholder
open Catalog

def paragraph1 : List String := ["בלוקח", "מן", "התגר", "אבל", "בלוקח", "מבעל", "הבית", "חייב", "להחזיר", "וכן", "תני", "תנא", "קמיה", "דרב", "נחמן", "ל\"ש", "אלא", "בלוקח", "מן", "התגר", "אבל", "בלוקח", "מבעל", "הבית", "חייב", "להחזיר"]
def paragraph2 : List String := ["א\"ל", "רב", "נחמן", "וכי", "בעל", "הבית", "בעצמו", "דשן", "א\"ל", "איסמיה", "א\"ל", "לא", "תתרגם", "מתני'", "כגון", "שדשן", "ע\"י", "עבדו", "ושפחתו", "הכנענים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustReturn (fromHouseholder threshedByHousehold : Bool) := fromHouseholder && threshedByHousehold

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 3 = ["קמיה", "דרב", "נחמן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 9 = ["בלוקח", "מן", "התגר", "אבל", "בלוקח", "מבעל", "הבית", "חייב", "להחזיר"]) ∧
    (mustReturn false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 29).take 5 = ["וכי", "בעל", "הבית", "בעצמו", "דשן"]) ∧
    (mustReturn true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ProduceBoughtFromAHouseholder
