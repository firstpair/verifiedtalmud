import VerifiedTalmud.Catalog
/-! 84a:12–13. The first input is the speaker, the flag marks the promise to return to Torah. Rabbi Yoḥanan said “your strength for Torah”, Reish Lakish answered “your beauty for women”, and Rabbi Yoḥanan offered his sister if he returned. Sword, knife, dagger and spear are four blades; the hand sickle and harvest sickle two more. -/
namespace Talmud.StrengthForTorahBeautyForWomen
open Catalog

def paragraph12 : List String := ["יומא", "חד", "הוה", "קא", "סחי", "ר'", "יוחנן", "בירדנא", "חזייה", "ריש", "לקיש", "ושוור", "לירדנא", "אבתריה", "אמר", "ליה", "חילך", "לאורייתא", "אמר", "ליה", "שופרך", "לנשי", "א\"ל", "אי", "הדרת", "בך", "יהיבנא", "לך", "אחותי", "דשפירא", "מינאי", "קביל", "עליה", "בעי", "למיהדר", "לאתויי", "מאניה", "ולא", "מצי", "הדר"]
def paragraph13 : List String := ["אקרייה", "ואתנייה", "ושוייה", "גברא", "רבא", "יומא", "חד", "הוו", "מפלגי", "בי", "מדרשא", "הסייף", "והסכין", "והפגיון", "והרומח", "ומגל", "יד", "ומגל", "קציר", "מאימתי", "מקבלין", "טומאה", "משעת", "גמר", "מלאכתן"]

def words : List String := paragraph12 ++ paragraph13
abbrev offer (speaker : Person) (returnsToTorah : Bool) : String := if returnsToTorah then "my sister" else if speaker = «rabbi-yochanan-b-napacha» then "your strength for Torah" else "your beauty for women"
abbrev listed (blades sickles : Nat) : Nat := blades + sickles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 2 = ["חילך", "לאורייתא"]) ∧
    (offer «rabbi-yochanan-b-napacha» false = "your strength for Torah" ∧ offer «rabbi-shimon-b-lakish» false = "your beauty for women" ∧ offer «rabbi-yochanan-b-napacha» true = "my sister") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 51).take 8 = ["הסייף", "והסכין", "והפגיון", "והרומח", "ומגל", "יד", "ומגל", "קציר"]) ∧
    (listed 4 2 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrengthForTorahBeautyForWomen
