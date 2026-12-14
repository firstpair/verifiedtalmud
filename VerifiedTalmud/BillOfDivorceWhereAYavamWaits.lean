import VerifiedTalmud.Catalog
/-! 118b:14–15. One may confer a benefit on a person in absentia but not impose a liability. The flags mark a benefit and the person’s presence. Where her report is not believed and a yavam may exist she performs ḥalitza and is not taken in levirate marriage; when she is believed nothing further is required. -/
namespace Talmud.BillOfDivorceWhereAYavamWaits
open Catalog

def paragraph14 : List String := ["גמ׳", "בעא", "מיניה", "רבא", "מרב", "נחמן", "המזכה", "גט", "לאשתו", "במקום", "יבם", "מהו", "כיון", "דסניא", "ליה", "זכות", "הוא", "לה", "וזכין", "לאדם", "שלא", "בפניו", "או", "דלמא", "כיון", "דזימנין", "דרחמא", "ליה", "חוב", "הוא", "לה", "ואין", "חבין", "לאדם", "שלא", "בפניו"]
def paragraph15 : List String := ["אמר", "ליה", "תנינא", "וחוששין", "לדבריה", "וחולצת", "ולא", "מתייבמת"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayConfer (benefit present : Bool) : Bool := present || benefit
abbrev halitzaRequired (credible yavamExists : Bool) : Bool := yavamExists && !credible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (b p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 4 = ["וזכין", "לאדם", "שלא", "בפניו"]) ∧
    (mayConfer b p = false ↔ b = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 39).take 5 = ["וחוששין", "לדבריה", "וחולצת", "ולא", "מתייבמת"]) ∧
    (halitzaRequired false y = y ∧ halitzaRequired true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BillOfDivorceWhereAYavamWaits
