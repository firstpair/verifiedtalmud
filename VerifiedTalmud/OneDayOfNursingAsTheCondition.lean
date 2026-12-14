import VerifiedTalmud.Catalog
/-! 75b:13–16. The first flag selects Rav Ḥisda’s reading, the second Rabban Shimon ben Gamliel’s view, the third that the husband stated one day. Rav Ḥisda assigns the lenient baraita to Rabban Shimon ben Gamliel, taken as Rabban Shimon ben Gamliel II of the mishna, and the mishna to the Rabbis. With the same flags, Rava makes one day suffice only when the husband said one day; an unspecified condition requires the usual period. -/
namespace Talmud.OneDayOfNursingAsTheCondition
open Catalog

def paragraph13 : List String := ["אמר", "רב", "חסדא", "לא", "קשיא", "הא", "רבנן", "והא", "רבן", "שמעון", "בן", "גמליאל"]
def paragraph14 : List String := ["מתניתין", "רשב\"ג", "וברייתא", "רבנן"]
def paragraph15 : List String := ["הא", "מדסיפא", "רבן", "שמעון", "בן", "גמליאל", "הוי", "מכלל", "דרישא", "לאו", "רשב\"ג", "אלא", "ברייתא", "רשב\"ג", "היא", "דמיקל", "בתנאי", "מתני'", "רבנן"]
def paragraph16 : List String := ["רבא", "אמר", "לא", "קשיא", "כאן", "בסתם", "כאן", "במפרש"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev oneDayEnough (hisdaReading rashbagView specifiedOneDay : Bool) := if hisdaReading then rashbagView else specifiedOneDay

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חסדא", "לא", "קשיא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 7).take 5 = ["והא", "רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rava» then decide ((words.drop 35).take 6 = ["רבא", "אמר", "לא", "קשיא", "כאן", "בסתם"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["ברייתא", "רשב\"ג", "היא", "דמיקל", "בתנאי", "מתני'", "רבנן"]) ∧
    (oneDayEnough true r s = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 4 = ["כאן", "בסתם", "כאן", "במפרש"]) ∧
    (oneDayEnough false r s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.OneDayOfNursingAsTheCondition
