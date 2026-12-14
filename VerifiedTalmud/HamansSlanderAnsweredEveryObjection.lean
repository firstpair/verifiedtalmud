import VerifiedTalmud.Catalog
/-! 13b:16–17. The first flag says Haman answered each of the king’s objections, the second that his words were slander. Rava’s praise of his skill rests on both. The first flag says the people observe the commandments, the second that their Sages protect them. The king would hold back if either held; Haman claimed they slept from the commandments and were one people with their Sages. -/
namespace Talmud.HamansSlanderAnsweredEveryObjection
open Catalog

def paragraph16 : List String := ["ישנו", "עם", "אחד", "אמר", "רבא", "ליכא", "דידע", "לישנא", "בישא", "כהמן", "אמר", "ליה", "תא", "ניכלינהו", "אמר", "ליה", "מסתפינא", "מאלהיו", "דלא", "ליעביד", "בי", "כדעבד", "בקמאי", "אמר", "ליה", "ישנו", "מן", "המצות"]
def paragraph17 : List String := ["אמר", "ליה", "אית", "בהו", "רבנן", "אמר", "ליה", "עם", "אחד", "הן"]

def words : List String := paragraph16 ++ paragraph17
abbrev kingRestrained (observant sagesProtect : Bool) := observant || sagesProtect
abbrev perfectSlander (answersEach slanders : Bool) := answersEach && slanders

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 4 = ["אמר", "רבא", "ליכא", "דידע"]) else
  if p = «haman» then decide ((words.drop 7).take 3 = ["לישנא", "בישא", "כהמן"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «haman» = true ∧
     (words.drop 5).take 5 = ["ליכא", "דידע", "לישנא", "בישא", "כהמן"]) ∧
    (perfectSlander a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (o s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «haman» = true ∧
     (words.drop 30).take 8 = ["אית", "בהו", "רבנן", "אמר", "ליה", "עם", "אחד", "הן"]) ∧
    (kingRestrained o s = false ↔ o = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.HamansSlanderAnsweredEveryObjection
