import VerifiedTalmud.Catalog
/-! 93a:7–9. He rejects presumption but follows the majority. The first flag marks majority evidence, the second presumption alone. He follows a presumption about the animal itself, not the majority. The first flag marks such a presumption, the second majority evidence alone. -/
namespace Talmud.MajorityAndPresumptionOfTheGoringOx
open Catalog

def paragraph7 : List String := ["סברוה", "דרובא", "וחזקה", "כי", "הדדי", "נינהו", "לימא", "רב", "דאמר", "כר'", "אחא", "ושמואל", "דאמר", "כתנא", "קמא"]
def paragraph8 : List String := ["אמר", "לך", "רב", "אנא", "דאמרי", "אפילו", "לתנא", "קמא", "עד", "כאן", "לא", "קאמר", "תנא", "קמא", "התם", "אלא", "דלא", "אזלינן", "בתר", "חזקה", "אבל", "בתר", "רובא", "אזלינן"]
def paragraph9 : List String := ["ושמואל", "אמר", "לך", "אנא", "דאמרי", "אפילו", "לר'", "אחא", "עד", "כאן", "לא", "קאמר", "ר'", "אחא", "התם", "אלא", "דאזלינן", "בתר", "חזקה", "דהוא", "גופיה", "מוחזק", "אבל", "בתר", "רובא", "לא", "אזלינן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev firstTannaDecides (majority presumptionOnly : Bool) := majority && !presumptionOnly
abbrev achaDecides (selfPresumed majorityOnly : Bool) := selfPresumed && !majorityOnly

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["לימא", "רב", "דאמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["ושמואל", "דאמר", "כתנא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 9 = ["אלא", "דלא", "אזלינן", "בתר", "חזקה", "אבל", "בתר", "רובא", "אזלינן"]) ∧
    (firstTannaDecides m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 55).take 11 = ["דאזלינן", "בתר", "חזקה", "דהוא", "גופיה", "מוחזק", "אבל", "בתר", "רובא", "לא", "אזלינן"]) ∧
    (achaDecides true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MajorityAndPresumptionOfTheGoringOx
