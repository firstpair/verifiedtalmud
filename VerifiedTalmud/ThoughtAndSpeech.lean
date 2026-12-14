import VerifiedTalmud.Catalog
/-! 20b:20–21. Rav Ḥisda argues that if thought were like speech he should utter the words, so thought is not like speech. Rabbi Elazar, taken as ben Pedat, explains that he should not sit idle while everyone is engaged in it. -/
namespace Talmud.ThoughtAndSpeech
open Catalog

def paragraph20 : List String := ["ורב", "חסדא", "אמר", "הרהור", "לאו", "כדבור", "דמי", "דאי", "סלקא", "דעתך", "הרהור", "כדבור", "דמי", "יוציא", "בשפתיו"]
def paragraph21 : List String := ["אלא", "מאי", "הרהור", "לאו", "כדבור", "דמי", "למה", "מהרהר", "אמר", "רבי", "אלעזר", "כדי", "שלא", "יהו", "כל", "העולם", "עוסקין", "בו", "והוא", "יושב", "ובטל"]

def words : List String := paragraph20 ++ paragraph21
abbrev mustUtter (thoughtIsSpeech : Bool) := thoughtIsSpeech
abbrev idle (meditates : Bool) := !meditates

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 4 = ["הרהור", "לאו", "כדבור", "דמי"]) ∧
    (mustUtter t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 26).take 10 = ["כדי", "שלא", "יהו", "כל", "העולם", "עוסקין", "בו", "והוא", "יושב", "ובטל"]) ∧
    (idle m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThoughtAndSpeech
