import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38b:19–21. The first flag marks people standing behind the priests, the second that they face them. Abba son of Rav Minyamin bar Ḥiyya teaches that those behind the priests are not included. Abba Mar bar Rav Ashi then asks about those at the sides. The first flag marks a partition, the second that even iron does not separate. Rabbi Yehoshua ben Levi says even an iron partition does not divide Israel from their Father in heaven, so no partition blocks. -/
namespace Talmud.NoPartitionBeforeTheFather
open Catalog

def paragraph19 : List String := ["גופא", "תנא", "אבא", "בריה", "דרב", "מנימין", "בר", "חייא", "עם", "שאחורי", "כהנים", "אינן", "בכלל", "ברכה"]
def paragraph20 : List String := ["פשיטא", "אריכי", "באפי", "גוצי", "לא", "מפסקי", "תיבה", "לא", "מפסקא", "מחיצה", "מאי", "ת\"ש", "דאמר", "רבי", "יהושע", "בן", "לוי", "אפילו", "מחיצה", "של", "ברזל", "אינה", "מפסקת", "בין", "ישראל", "לאביהם", "שבשמים"]
def paragraph21 : List String := ["איבעיא", "להו", "צדדין", "מהו", "אמר", "אבא", "מר", "בר", "רב", "אשי", "ת\"ש", "דתנן", "נתכוון", "להזות", "לפניו"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev included (behindPriests facing : Bool) : Bool := !behindPriests && facing
abbrev partitionBlocks (isPartition evenIron : Bool) : Bool := isPartition && !evenIron

def inPassage (p : Person) : Bool :=
  if p = «abba-b-rav-minyamin-b-hiyya» then decide ((words.drop 2).take 6 = ["אבא", "בריה", "דרב", "מנימין", "בר", "חייא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 27).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «abba-mar-b-rav-ashi» then decide ((words.drop 46).take 5 = ["אבא", "מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abba-b-rav-minyamin-b-hiyya» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abba-mar-b-rav-ashi» = true ∧
     (words.drop 8).take 6 = ["עם", "שאחורי", "כהנים", "אינן", "בכלל", "ברכה"]) ∧
    (included true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «abba-b-rav-minyamin-b-hiyya» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abba-mar-b-rav-ashi» = true ∧
     (words.drop 31).take 6 = ["אפילו", "מחיצה", "של", "ברזל", "אינה", "מפסקת"]) ∧
    (partitionBlocks p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoPartitionBeforeTheFather
