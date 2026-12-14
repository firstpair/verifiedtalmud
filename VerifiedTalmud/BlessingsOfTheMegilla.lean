import VerifiedTalmud.Catalog
/-! 21b:5–6. The paragraph gives them by a three-letter abbreviation, one blessing for each letter. Rav Sheshet of Katarzya, who recited them before Rav Ashi, is not linked. The first version and Rava’s version each have one closing. Rav Pappa says both. -/
namespace Talmud.BlessingsOfTheMegilla
open Catalog

def paragraph5 : List String := ["לפניה", "מאי", "מברך", "רב", "ששת", "מקטרזיא", "איקלע", "לקמיה", "דרב", "אשי", "ובריך", "מנ\"ח"]
def paragraph6 : List String := ["לאחריה", "מאי", "מברך", "ברוך", "אתה", "ה'", "אלהינו", "מלך", "העולם", "(האל)", "הרב", "את", "ריבנו", "והדן", "את", "דיננו", "והנוקם", "את", "נקמתנו", "והנפרע", "לנו", "מצרינו", "והמשלם", "גמול", "לכל", "אויבי", "נפשנו", "ברוך", "אתה", "ה'", "הנפרע", "לישראל", "מכל", "צריהם", "רבא", "אמר", "האל", "המושיע", "אמר", "רב", "פפא", "הלכך", "נימרינהו", "לתרוייהו", "ברוך", "אתה", "ה'", "הנפרע", "לישראל", "מכל", "צריהם", "האל", "המושיע:"]

def words : List String := paragraph5 ++ paragraph6
abbrev closings (combine : Bool) : Nat := if combine then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["דרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["רבא", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 51).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["לפניה", "מאי", "מברך"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 53).take 3 = ["הלכך", "נימרינהו", "לתרוייהו"]) ∧
    (closings c = 2 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BlessingsOfTheMegilla
