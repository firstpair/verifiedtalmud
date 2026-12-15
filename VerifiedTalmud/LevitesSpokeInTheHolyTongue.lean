import VerifiedTalmud.Catalog
/-! 33b:1–2. First flag: the verse uses “answer” (ענייה); second: Rabbi Yehuda’s reading, which does not use it for ḥalitza. He uses it to teach that the Levites spoke in Hebrew. Rabbi Yehuda is the Tanna rabbi-yehudah-b-ilai. Word 1 is ענייה, word 2 is קול. He received the verbal analogy from “answer” and not from “voice”, and an analogy must be received. -/
namespace Talmud.LevitesSpokeInTheHolyTongue
open Catalog

def paragraph1 : List String := ["ורבי", "יהודה", "האי", "(דברים", "כה,", "ט)", "וענתה", "ואמרה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לאגמורי", "ללוים", "דבלשון", "הקודש"]
def paragraph2 : List String := ["ולילף", "קול", "ממשה", "ענייה", "ענייה", "גמיר", "קול", "קול", "לא", "גמיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev hebrewForLevites (vataneta yehudaView : Bool) : Bool := vataneta && yehudaView
abbrev learnsAnalogy (word : Nat) : Bool := decide (word = 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["מיבעי", "ליה", "לאגמורי", "ללוים", "דבלשון", "הקודש"]) ∧
    (hebrewForLevites true true = true ∧ hebrewForLevites v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 7 = ["ענייה", "ענייה", "גמיר", "קול", "קול", "לא", "גמיר"]) ∧
    (learnsAnalogy 1 = true ∧ learnsAnalogy 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevitesSpokeInTheHolyTongue
