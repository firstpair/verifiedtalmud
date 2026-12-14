import VerifiedTalmud.Catalog
/-! 3b:6–7. A court with an odd number of judges cannot split evenly. Rabbi Eliezer son of Rabbi Yosei HaGelili reads “to incline after the majority” as a command to make such a court. The flag marks Rabbi Yehuda’s view. The mishna gives seventy-one, an odd court; Rabbi Yehuda says seventy, which Rabbi Yoshiya is said to follow. -/
namespace Talmud.CourtThatCanIncline
open Catalog

def paragraph6 : List String := ["ור'", "יאשיה", "לית", "ליה", "ב\"ד", "נוטה", "והתניא", "רבי", "אליעזר", "בנו", "של", "רבי", "יוסי", "הגלילי", "אומר", "מה", "תלמוד", "לומר", "(שמות", "כג,", "ב)", "לנטות", "אחרי", "רבים", "להטות", "התורה", "אמרה", "עשה", "לך", "ב\"ד", "נוטה"]
def paragraph7 : List String := ["סבר", "לה", "כרבי", "יהודה", "דאמר", "שבעים", "דתנן", "סנהדרי", "גדולה", "היתה", "של", "שבעים", "ואחד", "ר'", "יהודה", "אומר", "שבעים"]

def words : List String := paragraph6 ++ paragraph7
abbrev canIncline (judges : Nat) : Bool := judges % 2 == 1
abbrev greatSanhedrin (yehudaView : Bool) : Nat := if yehudaView then 70 else 71

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 0).take 3 = ["ור'", "יאשיה", "לית"]) else
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 7).take 7 = ["רבי", "אליעזר", "בנו", "של", "רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 10).take 4 = ["של", "רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 4 = ["ר'", "יהודה", "אומר", "שבעים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["עשה", "לך", "ב\"ד", "נוטה"]) ∧
    (canIncline 71 = true ∧ canIncline 23 = true ∧ canIncline 70 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 10 = ["סנהדרי", "גדולה", "היתה", "של", "שבעים", "ואחד", "ר'", "יהודה", "אומר", "שבעים"]) ∧
    (canIncline (greatSanhedrin y) = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.CourtThatCanIncline
