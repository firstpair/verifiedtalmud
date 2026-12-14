import VerifiedTalmud.Catalog
/-! 43a:4–5. The first flag marks a blemish that disqualifies an animal, permanent or transient; the second one of the further blemishes listed for a person, such as the shapes of the head. The first flag marks Rabbi Yehuda’s view, the second a humped back; the Rabbis, the first flag false, disqualify him. -/
namespace Talmud.BlemishesOfPriestsAndHumpbacks
open Catalog

def paragraph4 : List String := ["מתני׳", "מומין", "אלו", "בין", "קבועין", "בין", "עוברים", "פוסלין", "באדם", "ויתר", "עליהן", "הכילון", "והלפתן", "והמקבן", "ושראשו", "שקוט", "וסקיפת"]
def paragraph5 : List String := ["ובעלי", "חטרות", "רבי", "יהודה", "מכשיר", "וחכמים", "פוסלין", "הקרח", "פסול", "איזהו", "קרח", "כל", "שאין", "לו", "שיטה", "של", "שער", "מוקפת", "מאוזן", "לאוזן", "אם", "יש", "לו", "ה\"ז", "כשר:"]

def words : List String := paragraph4 ++ paragraph5
abbrev disqualifiesPriest (animalBlemish humanOnly : Bool) := animalBlemish || humanOnly
abbrev fitForService (yehudaView humped : Bool) := yehudaView || !humped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["רבי", "יהודה", "מכשיר"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["מומין", "אלו", "בין", "קבועין", "בין", "עוברים", "פוסלין", "באדם"]) ∧
    (disqualifiesPriest true h = true ∧ disqualifiesPriest a true = true ∧ disqualifiesPriest false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 7 = ["ובעלי", "חטרות", "רבי", "יהודה", "מכשיר", "וחכמים", "פוסלין"]) ∧
    (fitForService true true = true ∧ fitForService false true = false ∧ fitForService v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BlemishesOfPriestsAndHumpbacks
