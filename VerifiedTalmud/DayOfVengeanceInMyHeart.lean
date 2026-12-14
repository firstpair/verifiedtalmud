import VerifiedTalmud.Catalog
/-! 99a:8. The first flag marks revealing to the heart, the second to the limbs; God revealed it to His heart but not to His limbs. The first flag marks Reish Lakish’s reading, the second the ministering angels; on his reading it was hidden from them. -/
namespace Talmud.DayOfVengeanceInMyHeart
open Catalog

def words : List String := ["מאי", "יום", "נקם", "בלבי", "א\"ר", "יוחנן", "ללבי", "גליתי", "לאבריי", "לא", "גליתי", "ר\"ש", "בן", "לקיש", "אמר", "ללבי", "גליתי", "למלאכי", "השרת", "לא", "גליתי"]

abbrev revealedTo (heart limbs : Bool) := heart && !limbs
abbrev hiddenFromAngels (followsReishLakish angels : Bool) := followsReishLakish && !angels

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 4 = ["ר\"ש", "בן", "לקיש", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 5 = ["ללבי", "גליתי", "לאבריי", "לא", "גליתי"]) ∧
    (revealedTo true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 6 = ["ללבי", "גליתי", "למלאכי", "השרת", "לא", "גליתי"]) ∧
    (hiddenFromAngels true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DayOfVengeanceInMyHeart
