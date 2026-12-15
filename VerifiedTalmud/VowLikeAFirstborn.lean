import VerifiedTalmud.Catalog
/-! 12b:8–9. The flags mark that the firstborn’s blood was already sprinkled and that the vower refers to its original status. Rabbi Ya’akov forbids, which the model gives when the vow refers to the original status; Rabbi Yehuda permits once the blood was sprinkled and the vow refers to the present status. The Tanna Rabbi Ya’akov is taken as Rabbi Ya’akov ben Korshai. Before the sprinkling the firstborn is forbidden on any reading, so the one who permits would have no reason; the dispute must be about the status referred to. -/
namespace Talmud.VowLikeAFirstborn
open Catalog

def paragraph8 : List String := ["לימא", "כתנאי", "הרי", "עלי", "כבכור", "רבי", "יעקב", "אוסר", "ורבי", "יהודה", "מתיר"]
def paragraph9 : List String := ["היכי", "דמי", "אי", "נימא", "לפני", "זריקת", "דמים", "מאי", "טעמא", "דמאן", "דשרי", "ואי", "לאחר", "זריקת", "דמים", "מאי", "טעמא", "דמאן", "דאסר", "אלא", "לאו"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenByVow (afterSprinkling refersToOriginal : Bool) : Bool := !afterSprinkling || refersToOriginal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 5).take 3 = ["רבי", "יעקב", "אוסר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ורבי", "יהודה", "מתיר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["רבי", "יעקב", "אוסר", "ורבי", "יהודה", "מתיר"]) ∧
    (forbiddenByVow a true = true ∧ forbiddenByVow true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["אי", "נימא", "לפני", "זריקת", "דמים"]) ∧
    (forbiddenByVow false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VowLikeAFirstborn
