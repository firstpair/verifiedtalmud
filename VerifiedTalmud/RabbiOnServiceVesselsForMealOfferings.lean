import VerifiedTalmud.Catalog
/-! 96a:15–16. They asked Rabbi (Yehuda HaNasi), who cites Ezekiel 46:20 placing the meal offering with the guilt and sin offerings. As guilt and sin offerings require a vessel, so does the meal offering compared to them. The flag marks a guilt or sin offering. -/
namespace Talmud.RabbiOnServiceVesselsForMealOfferings
open Catalog

def paragraph15 : List String := ["גמ׳", "כל", "המנחות", "יש", "בהן", "מעשה", "כלי", "מבפנים:", "שאלו", "את", "רבי", "זו", "מנין", "אמר", "להם", "הרי", "הוא", "אומר", "(יחזקאל", "מו,", "כ)", "ויאמר", "אלי", "זה", "המקום", "אשר", "יבשלו", "שם", "הכהנים", "(את", "החטאת", "ואת", "האשם)", "אשר", "יאפו", "את", "המנחה", "לבלתי", "הוציא", "אל", "החצר", "החיצונה"]
def paragraph16 : List String := ["מנחה", "דומיא", "דאשם", "וחטאת", "מה", "אשם", "וחטאת", "טעונין", "כלי", "אף", "מנחה", "נמי", "טעונה", "כלי:"]

def words : List String := paragraph15 ++ paragraph16
abbrev needsVessel (p : Person) (guiltOrSin comparedMeal : Bool) : Bool := decide (p = «rabi») && (guiltOrSin || comparedMeal)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["את", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 5 = ["שאלו", "את", "רבי", "זו", "מנין"]) ∧
    (needsVessel «rabi» true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 46).take 10 = ["מה", "אשם", "וחטאת", "טעונין", "כלי", "אף", "מנחה", "נמי", "טעונה", "כלי:"]) ∧
    (needsVessel «rabi» g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RabbiOnServiceVesselsForMealOfferings
