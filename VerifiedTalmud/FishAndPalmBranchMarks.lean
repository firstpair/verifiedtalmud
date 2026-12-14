import VerifiedTalmud.Catalog
/-! 87b:1–3. The numbers stand for a fish, a palm branch, the letter samekh, the letter ayin and a mast. The answer says no one is so brazen as to make his father’s name his mark. -/
namespace Talmud.FishAndPalmBranchMarks
open Catalog

def paragraph1 : List String := ["ודלמא", "בשמא", "דאבוה", "חתים", "לא", "שביק", "איניש", "שמיה", "וחתים", "שמא", "דאבוה"]
def paragraph2 : List String := ["ודילמא", "סימנא", "שוייה", "דהא", "רב", "צייר", "כוורא", "רבי", "חנינא", "חרותא", "רב", "חסדא", "סמ\"ך", "רב", "הושעיא", "עי\"ן", "רבה", "בר", "רב", "הונא", "צייר", "מכותא"]
def paragraph3 : List String := ["לא", "חציף", "איניש", "לשויי", "לשמא", "דאבוה", "סימנא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def mark (p : Person) : Nat := if p = «rav» then 1 else if p = «rabbi-chanina-b-chama» then 2 else if p = «rav-chisda» then 3 else if p = «rav-hoshaya» then 4 else if p = «rabbah-b-rav-huna» then 5 else 0
abbrev plausible (fathersName asMark : Bool) := !(fathersName && asMark)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 15).take 2 = ["רב", "צייר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 18).take 2 = ["רבי", "חנינא"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["רב", "חסדא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 24).take 2 = ["רב", "הושעיא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 27).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 15).take 8 = ["רב", "צייר", "כוורא", "רבי", "חנינא", "חרותא", "רב", "חסדא"]) ∧
    (mark «rav» ≠ mark «rabbi-chanina-b-chama» ∧ mark «rav-chisda» ≠ mark «rav-hoshaya» ∧ mark «rabbah-b-rav-huna» = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 33).take 7 = ["לא", "חציף", "איניש", "לשויי", "לשמא", "דאבוה", "סימנא"]) ∧
    (plausible true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FishAndPalmBranchMarks
