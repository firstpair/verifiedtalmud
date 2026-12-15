import VerifiedTalmud.Catalog
/-! 68a:16–17. The flags mark dawn of the sixteenth of Nisan and the sacrifice of the omer. Even while the Temple stands, dawn permits; the omer also permits. With the same flags: the preferred way is to wait after dawn until the omer is sacrificed; dawn alone permits the crop but not in the preferred way. -/
namespace Talmud.DawnPermitsTheNewCrop
open Catalog

def paragraph16 : List String := ["ר'", "יוחנן", "וריש", "לקיש", "דאמרי", "תרוייהו", "אפילו", "בזמן", "שבית", "המקדש", "קיים", "האיר", "מזרח", "מתיר", "והכתיב", "עד", "הביאכם", "למצוה"]
def paragraph17 : List String := ["משקרב", "העומר", "הותר", "חדש", "מיד", "למצוה"]

def words : List String := paragraph16 ++ paragraph17
abbrev newCropPermitted (dawn omerBrought : Bool) := dawn || omerBrought
abbrev preferred (dawn omerBrought : Bool) := dawn && omerBrought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (d o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 8 = ["אפילו", "בזמן", "שבית", "המקדש", "קיים", "האיר", "מזרח", "מתיר"]) ∧
    (newCropPermitted true o = true ∧ newCropPermitted false false = false ∧ newCropPermitted d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 6 = ["משקרב", "העומר", "הותר", "חדש", "מיד", "למצוה"]) ∧
    (preferred true true = true ∧ preferred true false = false ∧ preferred false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DawnPermitsTheNewCrop
