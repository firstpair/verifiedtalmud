import VerifiedTalmud.Catalog
/-! 2a:5. In Rabban Shimon ben Gamliel’s three-stage procedure, number the stages from zero. For the stated sequence of panel sizes, an increase of exactly two seats identifies adjacent stages. The exceptional panel that suffices after the fact matches Rabbi Meir’s count and is smaller by four than the ordinary concluding panel. Only the opening stage matches it. -/
namespace Talmud.GamlielAndTheThreeStagesOfIntercalation
open Catalog

def words : List String := ["עיבור", "החדש", "בשלשה", "עיבור", "השנה", "בשלשה", "דברי", "ר\"מ", "רבן", "שמעון", "בן", "גמליאל", "אומר", "בשלשה", "מתחילין", "ובחמשה", "נושאין", "ונותנין", "וגומרין", "בשבעה", "ואם", "גמרו", "בג'", "מעוברת:"]

def seats (stage : Nat) := 3 + 2*stage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["ר\"מ"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 7 = ["בשלשה", "מתחילין", "ובחמשה", "נושאין", "ונותנין", "וגומרין", "בשבעה"]) ∧
    (a ≤ 2 → b ≤ 2 → (seats b = seats a+2 ↔ b = a+1)) := by
  refine ⟨by decide, ?_⟩
  unfold seats
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 5 = ["עיבור", "השנה", "בשלשה", "דברי", "ר\"מ"] ∧
     (words.drop 20).take 4 = ["ואם", "גמרו", "בג'", "מעוברת:"]) ∧
    ((seats n = 3 ↔ n = 0) ∧ seats 2 = 3+4) := by
  refine ⟨by decide, ?_⟩
  unfold seats
  omega

end Talmud.GamlielAndTheThreeStagesOfIntercalation
