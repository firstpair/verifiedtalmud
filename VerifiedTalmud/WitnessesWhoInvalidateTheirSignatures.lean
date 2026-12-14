import VerifiedTalmud.Catalog
/-! 18b:7. The first flag marks Rabbi Meir’s view, the second that the signatures are known from elsewhere. Rabbi Meir: not believed; the Rabbis: believed, unless the signatures are known otherwise. Reish Lakish is cited for Rabbi Meir’s reason about minors. The mouth that prohibited is the mouth that permitted: one and the same testimony (1). -/
namespace Talmud.WitnessesWhoInvalidateTheirSignatures
open Catalog

def words : List String := ["תנו", "רבנן", "אין", "נאמנים", "לפוסלו", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "נאמנים", "בשלמא", "לרבנן", "כי", "טעמייהו", "שהפה", "שאסר", "הוא", "הפה", "שהתיר", "אלא", "לר'", "מאיר", "מ\"ט", "בשלמא", "פסולי", "עדות", "מלוה", "גופיה", "מעיקרא", "מידק", "דייק", "ומחתם", "קטנים", "נמי", "כדרשב\"ל", "דאמר", "ריש", "לקיש"]

abbrev credible (meirView knownOtherwise : Bool) : Bool := !meirView && !knownOtherwise
abbrev mouths : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 37).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (m k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 9 = ["אין", "נאמנים", "לפוסלו", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "נאמנים"]) ∧
    (credible m k = true ↔ (m = false ∧ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 5 = ["שהפה", "שאסר", "הוא", "הפה", "שהתיר"]) ∧
    (mouths = 1 ∧ credible false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesWhoInvalidateTheirSignatures
