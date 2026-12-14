import VerifiedTalmud.Catalog
/-! 36a:3–4. The first flag marks a pudding of teruma (with garlic and oil of ordinary food); the second that he touched part of it. A non-priest is flogged for an olive-bulk of the mixture, so the teruma minority counts. The first flag marks that ruling, the second a teruma minority mixed in. -/
namespace Talmud.PuddingTouchedByATevulYom
open Catalog

def paragraph3 : List String := ["יתיב", "רב", "דימי", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "אביי", "המקפה", "של", "תרומה", "והשום", "והשמן", "של", "חולין", "ונגע", "טבול", "יום", "במקצתן", "פסל", "את", "כולן", "מקפה", "של", "חולין", "והשום", "והשמן", "של", "תרומה", "ונגע", "טבול", "יום", "במקצתן", "לא", "פסל", "אלא", "מקום", "מגעו"]
def paragraph4 : List String := ["והוינן", "בה", "מקום", "מגעו", "אמאי", "פסול", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מה", "טעם", "הואיל", "וזר", "לוקה", "עליה", "בכזית"]

def words : List String := paragraph3 ++ paragraph4
abbrev disqualifiesAll (puddingIsTeruma touchedPart : Bool) := puddingIsTeruma && touchedPart
abbrev contactSpotUnfit (outsiderFloggedForOlive mixedMinority : Bool) := outsiderFloggedForOlive && mixedMinority

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "דימי"]) else
  if p = «abaye» then decide ((words.drop 7).take 2 = ["איתיביה", "אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 45).take 5 = ["ואמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 3 = ["יוחנן", "מה", "טעם"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 14 = ["המקפה", "של", "תרומה", "והשום", "והשמן", "של", "חולין", "ונגע", "טבול", "יום", "במקצתן", "פסל", "את", "כולן"]) ∧
    (disqualifiesAll true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 5 = ["הואיל", "וזר", "לוקה", "עליה", "בכזית"]) ∧
    (contactSpotUnfit true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PuddingTouchedByATevulYom
