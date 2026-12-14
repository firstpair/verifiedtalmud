import VerifiedTalmud.Catalog
/-! 17b:2–3. The first flag says the brothers lived at the same time; the second that they share a father. Rav Yehuda, in Rav’s name, reads “dwell together” as excluding a brother who was not alive with the deceased. Rabba learns “brothers” from the sons of Jacob, who were brothers through the father, so a brother through the mother alone is excluded however they coexisted. -/
namespace Talmud.TogetherAndBrothersInLevirateMarriage
open Catalog

def paragraph2 : List String := ["אשת", "אחיו", "שלא", "היה", "בעולמו", "היכא", "כתיבא", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "קרא", "(דברים", "כה,", "ה)", "כי", "ישבו", "אחים", "יחדו", "שהיתה", "להם", "ישיבה", "אחת", "בעולם", "פרט", "לאשת", "אחיו", "שלא", "היה", "בעולמו", "יחדו", "מיוחדים", "בנחלה", "פרט", "לאחיו", "מן", "האם"]
def paragraph3 : List String := ["רבה", "אמר", "אחין", "מן", "האב", "יליף", "אחוה", "אחוה", "מבני", "יעקב", "מה", "להלן", "מן", "האב", "ולא", "מן", "האם", "אף", "כאן", "מן", "האב", "ולא", "מן", "האם"]

def words : List String := paragraph2 ++ paragraph3
abbrev leviratePossible (coexisted sameFather : Bool) : Bool := coexisted && sameFather

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 10).take 4 = ["אמר", "רב", "אמר", "קרא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 39).take 3 = ["רבה", "אמר", "אחין"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 26).take 6 = ["פרט", "לאשת", "אחיו", "שלא", "היה", "בעולמו"]) ∧
    (leviratePossible false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 56).take 7 = ["אף", "כאן", "מן", "האב", "ולא", "מן", "האם"]) ∧
    (leviratePossible c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TogetherAndBrothersInLevirateMarriage
