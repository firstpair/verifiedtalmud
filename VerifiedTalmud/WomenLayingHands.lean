import VerifiedTalmud.Catalog
/-! 96b:5–6. Each flag says that one of them agrees that women may lay hands by choice. A true flag marks a child. The inference applies the opposite rule to women, and the unattributed mishna is assigned to Rabbi Meir. -/
namespace Talmud.WomenLayingHands
open Catalog

def paragraph5 : List String := ["ודילמא", "סבר", "לה", "כר'", "יוסי", "דאמר", "נשים", "סומכות", "רשות", "לא", "ס\"ד", "דלא", "רבי", "מאיר", "סבר", "לה", "כרבי", "יוסי", "ולא", "רבי", "יהודה", "סבר", "לה", "כרבי", "יוסי"]
def paragraph6 : List String := ["לא", "רבי", "מאיר", "סבר", "לה", "כרבי", "יוסי", "דתנן", "אין", "מעכבין", "את", "התינוקות", "מלתקוע", "הא", "נשים", "מעכבין", "וסתם", "מתני'", "רבי", "מאיר"]

def words : List String := paragraph5 ++ paragraph6
abbrev agreesWithYose (meir yehuda : Bool) := meir || yehuda
abbrev prevented (child : Bool) := !child

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 1 = ["יהודה"]) else
  false

theorem textualCase (m y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 14 = ["דלא", "רבי", "מאיר", "סבר", "לה", "כרבי", "יוסי", "ולא", "רבי", "יהודה", "סבר", "לה", "כרבי", "יוסי"]) ∧
    (agreesWithYose m y = false ↔ m = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 8 = ["אין", "מעכבין", "את", "התינוקות", "מלתקוע", "הא", "נשים", "מעכבין"]) ∧
    (prevented c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WomenLayingHands
