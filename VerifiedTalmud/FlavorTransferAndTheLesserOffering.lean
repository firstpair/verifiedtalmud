import VerifiedTalmud.Catalog
/-! 97a:12. Follow the Gemara’s reconstruction, tracking stricter eating, vessel treatment and disqualification by contact from the more stringent component. Applying the two negatives despite transferred flavor conflicts with that reading. Abaye keeps the lesser offering’s own requirement. Rava attributes the exemption even then to Rabbi Shimon. Assume no other source of a cleaning obligation. -/
namespace Talmud.FlavorTransferAndTheLesserOffering
open Catalog

def words : List String := ["מתני׳", "בישל", "בו", "קדשים", "וחולין", "או", "קדשי", "קדשים", "וקדשים", "קלים", "אם", "יש", "בהן", "בנותן", "טעם", "הרי", "הקלים", "נאכלין", "כחמורין", "שבהן", "ואינן", "טעונין", "מריקה", "ושטיפה", "ואינן", "פוסלים", "במגע"]

def context97ap17 : List String := ["אמר", "אביי", "מאי", "אין", "טעונין", "דקאמר", "קדשי", "קדשים", "אבל", "קדשים", "קלים", "טעונין", "רבא", "אמר", "הא", "מני", "ר\"ש", "היא", "דאמר", "קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה"]
def context97ap14 : List String := ["גמ׳", "מאי", "קאמר", "אם", "יש", "בהן", "בנותן", "טעם", "הרי", "הקלין", "נאכלין", "כחמורין", "וטעונין", "מריקה", "ושטיפה", "ופוסלין", "במגע"]
def context97ap15 : List String := ["אין", "בהן", "בנותן", "טעם", "אין", "הקלין", "נאכלין", "כחמורים", "ואין", "טעונין", "מריקה", "ושטיפה", "ואין", "פוסלין", "במגע"]
def strict (taste : Bool) := (taste, taste, taste)
def scour (taste lesser abaye : Bool) := taste || (lesser && abaye)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context97ap17.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context97ap17.drop 12).take 2 = ["רבא", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((context97ap17.drop 16).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (taste : Bool) :
    ((words.drop 1).take 9 = ["בישל", "בו", "קדשים", "וחולין", "או", "קדשי", "קדשים", "וקדשים", "קלים"] ∧
     (words.drop 10).take 10 = ["אם", "יש", "בהן", "בנותן", "טעם", "הרי", "הקלים", "נאכלין", "כחמורין", "שבהן"] ∧
     (words.drop 20).take 7 = ["ואינן", "טעונין", "מריקה", "ושטיפה", "ואינן", "פוסלים", "במגע"]) ∧
    (((context97ap14.drop 12).take 5 = ["וטעונין", "מריקה", "ושטיפה", "ופוסלין", "במגע"] ∧ (context97ap15.drop 0).take 4 = ["אין", "בהן", "בנותן", "טעם"]) ∧ (strict taste = (taste,false,false) ↔ taste = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases taste <;> decide

theorem consequence (taste lesser : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["קדשי", "קדשים", "וקדשים", "קלים"] ∧
     (words.drop 20).take 4 = ["ואינן", "טעונין", "מריקה", "ושטיפה"]) ∧
    (((context97ap15.drop 0).take 4 = ["אין", "בהן", "בנותן", "טעם"] ∧ (context97ap17.drop 8).take 4 = ["אבל", "קדשים", "קלים", "טעונין"] ∧ (context97ap17.drop 19).take 6 = ["קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה"]) ∧ (scour taste lesser true ≠ scour taste lesser false ↔ taste = false ∧ lesser = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases taste <;> cases lesser <;> decide

end Talmud.FlavorTransferAndTheLesserOffering
