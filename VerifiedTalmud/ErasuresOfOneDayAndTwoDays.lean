import VerifiedTalmud.Catalog
/-! 164a:10–11. The first flag says the two erasures are of the same age; the second that the test departs from ordinary court practice. Rav Hoshaya says an erasure one day old does not look like one two days old. Rabbi Yirmeya rejects this for fear that other courts would err by imitating such procedures, so even a same-age test is not used. -/
namespace Talmud.ErasuresOfOneDayAndTwoDays
open Catalog

def paragraph10 : List String := ["ולקבלה", "לחתימות", "ידא", "דסהדי", "בבי", "דינא", "ולמחוק", "ולידמי", "אמר", "רב", "הושעיא", "אינו", "דומה", "נמחק", "בן", "יומו", "לנמחק", "בן", "שני", "ימים"]
def paragraph11 : List String := ["ולישהייה", "אמר", "רבי", "ירמיה", "חיישינן", "לב\"ד", "טועין:"]

def words : List String := paragraph10 ++ paragraph11
abbrev erasureTestAccepted (sameAge unusualProcedure : Bool) : Bool := sameAge && !unusualProcedure

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "הושעיא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 21).take 3 = ["אמר", "רבי", "ירמיה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 11).take 9 = ["אינו", "דומה", "נמחק", "בן", "יומו", "לנמחק", "בן", "שני", "ימים"]) ∧
    (erasureTestAccepted false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 24).take 3 = ["חיישינן", "לב\"ד", "טועין:"]) ∧
    (erasureTestAccepted s true = false ∧ erasureTestAccepted true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ErasuresOfOneDayAndTwoDays
