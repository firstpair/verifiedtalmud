import VerifiedTalmud.Catalog
/-! 14a:19–20. Test the strongest literal reading of neither. Use the field condition invoked in the objection as necessary for this case. With ownership of the produce fixed, the reading must leave room for the injured party’s rights in the courtyard. -/
namespace Talmud.NeitherPartyAndTheFieldCondition
open Catalog

def paragraph19 : List String := ["אימא", "סיפא", "לא", "לזה", "ולא", "לזה", "כגון", "חצר", "שאינו", "של", "שניהם", "חייב", "בה", "על", "השן", "ועל", "הרגל"]
def paragraph20 : List String := ["מאי", "לא", "לזה", "ולא", "לזה", "אילימא", "לא", "לזה", "ולא", "לזה", "כלל", "אלא", "דאחר", "והא", "בעינא", "ובער", "בשדה", "אחר", "וליכא"]

def words : List String := paragraph19 ++ paragraph20
abbrev fits1310 (victimRights produceHis : Bool) := victimRights = true ∧ produceHis = true

theorem textualCase (p : Bool) :
    ((words.drop 2).take 15 = ["לא", "לזה", "ולא", "לזה", "כגון", "חצר", "שאינו", "של", "שניהם", "חייב", "בה", "על", "השן", "ועל", "הרגל"]) ∧
    (¬ fits1310 false p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (v : Bool) :
    ((words.drop 22).take 8 = ["אילימא", "לא", "לזה", "ולא", "לזה", "כלל", "אלא", "דאחר"] ∧
     (words.drop 30).take 6 = ["והא", "בעינא", "ובער", "בשדה", "אחר", "וליכא"]) ∧
    (fits1310 v true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NeitherPartyAndTheFieldCondition
