import VerifiedTalmud.Catalog
/-! 60a:21–23. The first flag is Rabbi’s view, the second that the stain is found on the garment’s first wearing by her. On the first answer one clause is Rabbi’s and the other Rabban Shimon ben Gamliel’s, who allows attributing it. רשב״ג here, disputing Rabbi, is taken to be Rabban Shimon ben Gamliel II. On Rabbi’s view the stain may be attributed when it is found on her first wearing, not on the second. Rav Ashi then offers a third answer, that both follow Rabban Shimon ben Gamliel. -/
namespace Talmud.LentGarmentStainForRabbiAndRabbanShimon
open Catalog

def paragraph21 : List String := ["הא", "גופה", "קשיא", "רישא", "אמרת", "אין", "תולין", "סיפא", "אמרת", "תולין", "הא", "לא", "קשיא", "הא", "רבי", "והא", "רשב\"ג"]
def paragraph22 : List String := ["איכא", "דאמרי", "הא", "והא", "רבי", "הא", "בראשון", "שלה", "הא", "בשני", "שלה"]
def paragraph23 : List String := ["רב", "אשי", "אמר", "הא", "והא", "רשב\"ג", "ולא", "קשיא"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev mayAttribute (rabbiView firstWearing : Bool) : Bool := !rabbiView || firstWearing

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 14).take 1 = ["רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["רשב\"ג"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 7 = ["רישא", "אמרת", "אין", "תולין", "סיפא", "אמרת", "תולין"]) ∧
    (mayAttribute false f = true ∧ mayAttribute true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 6 = ["הא", "בראשון", "שלה", "הא", "בשני", "שלה"]) ∧
    (mayAttribute true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LentGarmentStainForRabbiAndRabbanShimon
