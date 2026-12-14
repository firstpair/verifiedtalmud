import VerifiedTalmud.Catalog
/-! 17b:2–3. The flags mark that we follow the Rabbis and that he heard his own words. Rabbi learns from “Hear” that one must make it audible; the Rabbis say he fulfilled the obligation even if he did not. So it is unfulfilled only if neither holds. The flags mark that he reads the Shema in order and that he reads it. One must not read it out of order, so the reading is valid with both. -/
namespace Talmud.HearWhatYourMouthUtters
open Catalog

def paragraph2 : List String := ["ורבי", "נמי", "הא", "כתיב", "שמע", "ההוא", "מיבעי", "ליה", "השמע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך", "ורבנן", "סברי", "כמאן", "דאמר", "הקורא", "את", "שמע", "ולא", "השמיע", "לאזנו", "יצא"]
def paragraph3 : List String := ["ורבנן", "נמי", "הכתיב", "והיו", "ההוא", "מיבעי", "ליה", "שלא", "יקרא", "למפרע", "ורבי", "שלא", "יקרא", "למפרע", "מנא", "ליה", "מדברים", "הדברים", "ורבנן", "דברים", "הדברים", "לא", "משמע", "להו"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfilledShema (rabbisView heardIt : Bool) : Bool := rabbisView || heardIt
abbrev validOrder (inOrder readAloud : Bool) : Bool := inOrder && readAloud

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["ורבי", "נמי"]) else
  false

theorem textualCase (r h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 6 = ["השמע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך"]) ∧
    (fulfilledShema r h = false ↔ r = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

theorem consequence (o r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 32).take 3 = ["שלא", "יקרא", "למפרע"]) ∧
    (validOrder o r = true ↔ o = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.HearWhatYourMouthUtters
