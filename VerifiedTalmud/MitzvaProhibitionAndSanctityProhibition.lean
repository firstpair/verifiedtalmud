import VerifiedTalmud.Catalog
/-! 20a:12–14. Label 1 is “mitzva prohibition”, 2 “sanctity prohibition”; the flags mark Rabbi Yehuda’s view and a secondary relative (rather than a widow for the High Priest). Abaye: it is a mitzva to obey the Sages, who forbade the secondary relatives. Rabbi Yehuda calls the widow for a High Priest and the divorcee for a common priest the mitzva prohibition, citing “these are the mitzvot”, and the secondary relatives the sanctity prohibition. -/
namespace Talmud.MitzvaProhibitionAndSanctityProhibition
open Catalog

def paragraph12 : List String := ["איסור", "מצוה", "שניות:", "אמאי", "קרי", "ליה", "איסור", "מצוה", "אמר", "אביי", "מצוה", "לשמוע", "דברי", "חכמים:"]
def paragraph13 : List String := ["איסור", "קדושה", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט:", "ואמאי", "קרי", "להו", "איסור", "קדושה", "דכתיב", "(ויקרא", "כא,", "ו)", "קדושים", "יהיו", "לאלהיהם"]
def paragraph14 : List String := ["תניא", "רבי", "יהודה", "מחליף", "איסור", "מצוה", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ואמאי", "קרי", "ליה", "איסור", "מצוה", "דכתי'", "(ויקרא", "כז,", "לד)", "אלה", "המצות"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev label (judahView secondary : Bool) : Nat := if secondary then (if judahView then 2 else 1) else (if judahView then 1 else 2)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["מצוה", "לשמוע", "דברי"]) ∧
    (label false true = 1 ∧ label false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 3 = ["רבי", "יהודה", "מחליף"]) ∧
    (label true true = 2 ∧ label true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MitzvaProhibitionAndSanctityProhibition
