import VerifiedTalmud.Catalog
/-! 41a:4–6. The flags mark a lashes offense and a capital offense. One would require forewarning for lashes only. The school of Rabbi (Yehuda HaNasi) supplies another source. The flags mark execution by the sword and by stoning. One would require forewarning only for the lighter sword. -/
namespace Talmud.SchoolOfRabbiOnForewarning
open Catalog

def paragraph4 : List String := ["דבי", "רבי", "תנא", "(דברים", "כב,", "כד)", "על", "דבר", "אשר", "ענה", "על", "עסקי", "דיבור"]
def paragraph5 : List String := ["וצריכא", "דאי", "כתב", "רחמנא", "אחותו", "הוה", "אמינא", "חייבי", "מלקות", "אין", "חייבי", "מיתות", "לא", "כתב", "רחמנא", "כי", "יזיד"]
def paragraph6 : List String := ["ואי", "כתב", "רחמנא", "וכי", "יזיד", "הוה", "אמינא", "הני", "מילי", "סייף", "דקיל", "אבל", "סקילה", "דחמורה", "אימא", "לא", "צריכא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fromSister (lashes death : Bool) : Bool := lashes && !death
abbrev fromIntentional (sword stoning : Bool) : Bool := sword && !stoning

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 6 = ["חייבי", "מלקות", "אין", "חייבי", "מיתות", "לא"]) ∧
    (fromSister l d = true → d = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 37).take 7 = ["הני", "מילי", "סייף", "דקיל", "אבל", "סקילה", "דחמורה"]) ∧
    (fromIntentional s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SchoolOfRabbiOnForewarning
