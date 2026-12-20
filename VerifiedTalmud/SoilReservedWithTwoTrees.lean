import VerifiedTalmud.Catalog
/-! 71b:1. Rav Huna’s argument initially addresses even Rabbi Akiva’s generous seller. If no ground is retained, nutrient use exposes the trees to a demand for removal. A passive cistern lacks that feature. Rabbi Shimon’s objection leads the discussion to restrict Rav Huna’s position to the Rabbis. A continuing soil right allows new planting when the reserved trees fall. -/
namespace Talmud.SoilReservedWithTwoTrees
open Catalog

def words : List String := ["אם", "איתא", "דלא", "שייר", "לימא", "ליה", "עקור", "אילנך", "שקול", "וזיל"]
def context71ap10 : List String := ["המקדיש", "את", "השדה", "הקדיש", "וכו':", "אמר", "רב", "הונא", "אע\"ג", "דאמור", "רבנן", "הקונה", "שני", "אילנות", "בתוך", "של", "חבירו", "הרי", "זה", "לא", "קנה", "קרקע", "מכר", "קרקע", "ושייר", "שני", "אילנות", "לפניו", "יש", "לו", "קרקע", "ואפילו", "לר\"ע", "דאמר", "מוכר", "בעין", "יפה", "מוכר", "הני", "מילי", "גבי", "בור", "ודות", "דלא", "קא", "מכחשי", "בארעא", "אבל", "אילנות", "דקא", "מכחשי", "בארעא"]
def context71bp2 : List String := ["תנן", "ר'", "שמעון", "אומר", "המקדיש", "את", "השדה", "לא", "הקדיש", "אלא", "חרוב", "המורכב", "וסדן", "השקמה", "ותני", "עלה", "אמר", "ר\"ש", "מה", "טעם", "הואיל", "ויונקין", "משדה", "הקדש"]
def context71bp4 : List String := ["ר\"ש", "דאמר", "כר\"ע", "ורב", "הונא", "דאמר", "כרבנן"]
def context71bp5 : List String := ["כרבנן", "פשיטא", "נפקא", "מינה", "דאי", "נפלי", "הדר", "שתיל", "להו"]


def removalDemand (draws retainedSoil : Bool) := draws && !retainedSoil
def mayReplant (fallen soil : Bool) := fallen && soil

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context71ap10.drop 5).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-akiva» then decide ((context71ap10.drop 32).take 1 = ["לר\"ע"]) else
  if p = «shimon-bar-yochai» then decide ((context71bp2.drop 2).take 2 = ["שמעון", "אומר"]) else
  false

theorem uproot (soil : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 10 = ["אם", "איתא", "דלא", "שייר", "לימא", "ליה", "עקור", "אילנך", "שקול", "וזיל"]) ∧
    (removalDemand false soil = false ∧ (removalDemand true soil = false ↔ soil = true)) := by
  refine ⟨by decide, ?_⟩
  cases soil <;> decide

theorem replant (fallen : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context71bp4.drop 3).take 4 = ["ורב", "הונא", "דאמר", "כרבנן"] ∧
     (context71bp5.drop 4).take 5 = ["דאי", "נפלי", "הדר", "שתיל", "להו"] ∧
     (words.drop 6).take 4 = ["עקור", "אילנך", "שקול", "וזיל"]) ∧
    ((mayReplant fallen true ≠ mayReplant fallen false ↔ fallen = true)) := by
  refine ⟨by decide, ?_⟩
  cases fallen <;> decide

end Talmud.SoilReservedWithTwoTrees
