import VerifiedTalmud.Catalog
/-! 120a:10. The same three-word conditional appears twice with the garment. The scroll has a different ending, despite the parallel syntax. The connective is identical and each clause repeats its own verb, but the verbs differ across the two nouns. -/
namespace Talmud.YehudahAndTheTwoBurningObjects
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "טלית", "שאחז", "בה", "האור", "מצד", "אחד", "נותנין", "עליה", "מים", "מצד", "אחר", "ואם", "כבתה", "כבתה", "מיתיבי", "טלית", "שאחז", "בה", "האור", "מצד", "אחד", "פושטה", "ומתכסה", "בה", "ואם", "כבתה", "כבתה", "וכן", "ספר", "תורה", "שאחז", "בו", "האור", "פושטו", "וקורא", "בו", "ואם", "כבה", "כבה"]

def endings := (List.range words.length).filter fun i => (words.drop i).take 3 == (words.drop 17).take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 3 = ["ואם", "כבתה", "כבתה"] ∧
     (words.drop 27).take 6 = ["פושטה", "ומתכסה", "בה", "ואם", "כבתה", "כבתה"] ∧
     (words.drop 39).take 6 = ["פושטו", "וקורא", "בו", "ואם", "כבה", "כבה"]) ∧
    (endings = [17,30] ∧ (words.drop 30).take 3 ≠ (words.drop 42).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 3 = ["ואם", "כבתה", "כבתה"] ∧
     (words.drop 42).take 3 = ["ואם", "כבה", "כבה"]) ∧
    (words[17]? = words[42]? ∧ words[18]? = words[19]? ∧ words[43]? = words[44]? ∧ words[18]? ≠ words[43]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahAndTheTwoBurningObjects
