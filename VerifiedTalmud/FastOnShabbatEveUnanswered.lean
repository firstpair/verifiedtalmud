import VerifiedTalmud.Catalog
/-! 40b:18–19. Neither Rav Huna nor Rav Yehuda had an answer. Rabba, a student in Rav Huna’s house, is taken as Rabba bar Naḥmani. Rava turns to a baraita about the Ninth of Av that falls on Shabbat; its content lies in the following paragraphs and is not modeled. -/
namespace Talmud.FastOnShabbatEveUnanswered
open Catalog

def paragraph18 : List String := ["ואמר", "רבה", "כי", "הוינן", "בי", "רב", "הונא", "איבעיא", "לן", "בר", "בי", "רב", "דיתיב", "בתעניתא", "במעלי", "שבתא", "מהו", "לאשלומי", "לא", "הוה", "בידיה", "אתאי", "לקמיה", "דרב", "יהודה", "ולא", "הוה", "בידיה"]
def paragraph19 : List String := ["אמר", "רבא", "נחזייה", "אנן", "דתניא", "ט'", "באב", "שחל", "להיות", "בשבת"]

def words : List String := paragraph18 ++ paragraph19
abbrev answers (huna yehuda : Bool) : Nat := huna.toNat + yehuda.toNat
abbrev resolved (mastersKnew baraitaFound : Bool) : Bool := mastersKnew || baraitaFound

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["ואמר", "רבה", "כי", "הוינן"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 4 = ["בי", "רב", "הונא", "איבעיא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 3 = ["לקמיה", "דרב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 28).take 3 = ["אמר", "רבא", "נחזייה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 10 = ["לא", "הוה", "בידיה", "אתאי", "לקמיה", "דרב", "יהודה", "ולא", "הוה", "בידיה"]) ∧
    (answers false false = 0 ∧ answers true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["נחזייה", "אנן", "דתניא"]) ∧
    (resolved false true = true ∧ resolved false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FastOnShabbatEveUnanswered
