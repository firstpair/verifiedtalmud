import VerifiedTalmud.Catalog
/-! 48a:8–9. When its end shows its beginning, as in Beit Ḥoron. The first flag marks that, the second a genuine gift. Only “they are yours only so my father may come” forbids; “they are yours, that my father may come” leaves it to the recipient. The first flag marks the first wording, the second the recipient’s discretion. -/
namespace Talmud.HoronGiftThatRevealedItsEnd
open Catalog

def paragraph8 : List String := ["גמ׳", "מעשה", "לסתור", "חסורי", "מיחסרא", "והכי", "קתני", "ואם", "הוכיח", "סופו", "על", "תחילתו", "אסור", "ומעשה", "נמי", "בבית", "חורון", "באחד", "דהוה", "סופו", "מוכיח", "על", "תחילתו"]
def paragraph9 : List String := ["אמר", "רבא", "לא", "שנו", "אלא", "דאמר", "ליה", "והינן", "לפניך", "אלא", "כדי", "שיבא", "אבא", "אבל", "א\"ל", "שיהו", "לפניך", "שיבא", "אבא", "מדעתך", "הוא", "דא\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev giftForbidden (endRevealsIntent realGift : Bool) := endRevealsIntent || !realGift
abbrev forbiddenRava (onlySoFatherComes atYourDiscretion : Bool) := onlySoFatherComes && !atYourDiscretion

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 4 = ["אמר", "רבא", "לא", "שנו"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["ואם", "הוכיח", "סופו", "על", "תחילתו", "אסור"]) ∧
    (giftForbidden true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 5 = ["שיהו", "לפניך", "שיבא", "אבא", "מדעתך"]) ∧
    (forbiddenRava o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HoronGiftThatRevealedItsEnd
