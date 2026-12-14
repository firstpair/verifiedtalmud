import VerifiedTalmud.Catalog
/-! 56b:4–5. The case concerns demai, which Rava says was treated leniently. Only when the rabbinic obligation is certain. -/
namespace Talmud.CertainAndDoubtfulRabbinicLaw
open Catalog

def paragraph4 : List String := ["דתנן", "החמרין", "שנכנסו", "לעיר", "ואמר", "אחד", "מהן", "שלי", "חדש", "ושל", "חברי", "ישן", "שלי", "אינו", "מתוקן", "ושל", "חברי", "מתוקן", "אין", "נאמנים", "רבי", "יהודה", "אומר", "נאמנים"]
def paragraph5 : List String := ["אמר", "אביי", "ודאי", "דדבריהם", "עבדו", "רבנן", "חיזוק", "ספק", "דדבריהם", "לא", "עבדו", "רבנן", "חיזוק", "רבא", "אמר", "בדמאי", "הקילו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev believed (yehudaView demai : Bool) := yehudaView && demai
abbrev reinforced (rabbinic certain : Bool) := !rabbinic || certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["רבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 24).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 37).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["אין", "נאמנים", "רבי", "יהודה", "אומר", "נאמנים"]) ∧
    (believed y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 11 = ["ודאי", "דדבריהם", "עבדו", "רבנן", "חיזוק", "ספק", "דדבריהם", "לא", "עבדו", "רבנן", "חיזוק"]) ∧
    (reinforced true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CertainAndDoubtfulRabbinicLaw
