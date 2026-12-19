import VerifiedTalmud.Catalog
/-! 25b:5. Rabbi Abba bar Zavda reports Rav’s exception for a mourner. Number days starting at one. Compare the ordinary first day to Ezekiel’s explicit instruction in the preceding passage. His individual command overrides the modeled exemption. -/
namespace Talmud.MourningFirstDayTefillin
open Catalog

def words : List String := ["וה\"מ", "ביום", "ראשון", "דכתיב", "(עמוס", "ח,", "י)", "ואחריתה", "כיום", "מר"]

def context25bp4 : List String := ["גופא", "א\"ר", "אבא", "בר", "זבדא", "אמר", "רב", "אבל", "חייב", "בכל", "מצות", "האמורות", "בתורה", "חוץ", "מתפילין", "שהרי", "נאמר", "בהן", "פאר", "מדאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "פארך", "חבוש", "עליך", "וגו'", "את", "הוא", "דמיחייבת", "אבל", "כ\"ע", "פטירי"]
def exempt (personalCommand : Bool) (day : Nat) :=
  !personalCommand && decide (day = 1)
def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((context25bp4.drop 1).take 4 = ["א\"ר", "אבא", "בר", "זבדא"]) else
  if p = «rav» then decide ((context25bp4.drop 5).take 3 = ["אמר", "רב", "אבל"]) else
  if p = «ezekiel» then decide ((context25bp4.drop 22).take 1 = ["ליחזקאל"]) else
  false

theorem textualCase (day : Nat) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 3 = ["וה\"מ", "ביום", "ראשון"]) ∧
    (exempt false day = true ↔ day = 1) := by
  refine ⟨by decide, ?_⟩
  simp [exempt]

theorem consequence  :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 7).take 3 = ["ואחריתה", "כיום", "מר"]) ∧
    (exempt false 1 = true ∧ exempt true 1 = false ∧ exempt false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MourningFirstDayTefillin
