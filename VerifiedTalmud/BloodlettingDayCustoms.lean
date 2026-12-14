import VerifiedTalmud.Catalog
/-! 129a:16. Take the three leafings as three yearly seasons. Shmuel is served a dish and Rava seeks aged wine, so the model marks only the three whose drinking has a stated limit. -/
namespace Talmud.BloodlettingDayCustoms
open Catalog

def words : List String := ["שמואל", "ביומא", "דעבד", "מילתא", "עבדי", "ליה", "תבשילא", "דטחלי", "ר'", "יוחנן", "שתי", "עד", "דנפיק", "תיהיא", "מאוניה", "ורב", "נחמן", "שתי", "עד", "דקפי", "טחליה", "רב", "יוסף", "שתי", "עד", "דנפיק", "מריבדא", "דכוסילתא", "רבא", "מהדר", "אחמרא", "בר", "תלתא", "טרפי"]

abbrev drankUntil (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha») || decide (p = «rav-nachman-b-yaakov») || decide (p = «rav-yosef-b-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 1 = ["נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 1 = ["יוסף"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 3 = ["בר", "תלתא", "טרפי"]) ∧
    (n = 3 → n - 1 = 2 ∧ n + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 2 = ["תבשילא", "דטחלי"] ∧
     (words.drop 10).take 5 = ["שתי", "עד", "דנפיק", "תיהיא", "מאוניה"]) ∧
    (drankUntil «rabbi-yochanan-b-napacha» = true ∧ drankUntil «rav-nachman-b-yaakov» = true ∧ drankUntil «rav-yosef-b-chiyya» = true ∧ drankUntil «shmuel-(amora)» = false ∧ drankUntil «rava» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodlettingDayCustoms
