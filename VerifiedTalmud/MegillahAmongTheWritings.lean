import VerifiedTalmud.Catalog
/-! 19b:2–3. Rabbi Ḥiyya bar Abba, citing Rabbi Yoḥanan, says not; but this was qualified: it was taught of reading in public. The first flag is a Megilla among the Writings; the second a public reading. Rabbi Yoḥanan calls the gap a halakha to Moses from Sinai, qualified as needed only so that the scroll not tear. The first flag is a gap left; the second that it would otherwise tear. -/
namespace Talmud.MegillahAmongTheWritings
open Catalog

def paragraph2 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הקורא", "במגילה", "הכתובה", "בין", "הכתובים", "לא", "יצא", "ומחו", "לה", "אמוחא", "בצבור", "שנו"]
def paragraph3 : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "שיור", "התפר", "הלכה", "למשה", "מסיני", "ומחו", "לה", "אמוחא", "ולא", "אמרו", "אלא", "כדי", "שלא", "יקרע"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfills (amongWritings inPublic : Bool) := !amongWritings || !inPublic
abbrev stitchingValid (gapLeft willTear : Bool) := gapLeft || !willTear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 12 = ["הקורא", "במגילה", "הכתובה", "בין", "הכתובים", "לא", "יצא", "ומחו", "לה", "אמוחא", "בצבור", "שנו"]) ∧
    (fulfills true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["ולא", "אמרו", "אלא", "כדי", "שלא", "יקרע"]) ∧
    (stitchingValid g true = g ∧ stitchingValid g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MegillahAmongTheWritings
