import VerifiedTalmud.Catalog
/-! 13b:6–7. The flags mark that we follow Rabbi Meir and that the note includes a property guarantee. Rabbi Meir allows liened property only with a guarantee; the Rabbis allow it with both kinds of note. For a note under Rabbi Meir’s view the flags mark Rabbi Elazar’s reading, a guarantee, and that the creditor seeks unsold property. Rabbi Elazar said such a note without a guarantee collects from nothing; the baraita lets it collect from unsold property. This Rabbi Elazar is the Amora Rabbi Elazar ben Pedat, whose statement on 13a the baraita refutes. -/
namespace Talmud.GuaranteeAndCollusionRefuted
open Catalog

def paragraph6 : List String := ["שהיה", "רבי", "מאיר", "אומר", "שטרי", "שיש", "בהם", "אחריות", "נכסים", "גובה", "מנכסים", "משועבדים", "ושאין", "בהם", "אחריות", "נכסים", "גובה", "מנכסים", "בני", "חורין", "וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "גובה", "מנכסים", "משועבדים"]
def paragraph7 : List String := ["תיובתא", "דרבי", "אלעזר", "בחדא", "דאמר", "לרבי", "מאיר", "שטר", "שאין", "בו", "אחריות", "נכסים", "אינו", "גובה", "מנכסים", "משועבדים", "ולא", "מנכסים", "בני", "חורין", "וקאמר", "בין", "לר'", "מאיר", "בין", "לרבנן", "לא", "חיישינן", "לקנוניא"]

def words : List String := paragraph6 ++ paragraph7
abbrev fromLiened (meirView guarantee : Bool) : Bool := !meirView || guarantee
abbrev collects (elazarReading guarantee freeProperty : Bool) : Bool := guarantee || (freeProperty && !elazarReading)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 30).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem textualCase (m g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 9 = ["וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "גובה", "מנכסים", "משועבדים"]) ∧
    (fromLiened m g = false ↔ m = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

theorem consequence (e f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 8 = ["אינו", "גובה", "מנכסים", "משועבדים", "ולא", "מנכסים", "בני", "חורין"]) ∧
    (collects e false f = true ↔ e = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.GuaranteeAndCollusionRefuted
