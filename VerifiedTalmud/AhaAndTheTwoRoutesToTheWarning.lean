import VerifiedTalmud.Catalog
/-! 81a:21. The two derivations use different comparison terms, then repeat the same twelve-word stretch before one abbreviates the condition. The comparison covers both the premise and the start of the conclusion. In the final clauses the abbreviation occupies one word in place of three. The two statements have the same last word, while their lengths differ by two. -/
namespace Talmud.AhaAndTheTwoRoutesToTheWarning
open Catalog

def words : List String := ["דבי", "ר'", "ישמעאל", "תנא", "נאמר", "כאן", "עינוי", "ונאמר", "להלן", "עינוי", "מה", "להלן", "לא", "ענש", "אלא", "אם", "כן", "הזהיר", "אף", "כאן", "לא", "ענש", "אא\"כ", "הזהיר", "רב", "אחא", "בר", "יעקב", "אמר", "יליף", "שבת", "שבתון", "משבת", "בראשית", "מה", "להלן", "לא", "ענש", "אלא", "אם", "כן", "הזהיר", "אף", "כאן", "לא", "ענש", "אלא", "אם", "כן", "הזהיר"]

def conditionAt := [10]
def ending := 34

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 24).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 6 = ["נאמר", "כאן", "עינוי", "ונאמר", "להלן", "עינוי"] ∧
     (words.drop 29).take 5 = ["יליף", "שבת", "שבתון", "משבת", "בראשית"]) ∧
    (let i := conditionAt.headD 0; (words.drop i).take 12 = (words.drop ending).take 12 ∧ words[i+12]? ≠ words[ending+12]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 4 = ["לא", "ענש", "אא\"כ", "הזהיר"] ∧
     (words.drop 12).take 6 = ["לא", "ענש", "אלא", "אם", "כן", "הזהיר"]) ∧
    (let i := 20; words[i+3]? = words.getLast? ∧ words.length-(ending+10) = 6 ∧ words[i+3]? ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhaAndTheTwoRoutesToTheWarning
