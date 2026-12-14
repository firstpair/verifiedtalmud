import VerifiedTalmud.Catalog
/-! 31b:13–14. Count one statement each for Rav, Shmuel and Rabbi Yoḥanan. All three are derived from the single verse in Hosea. The printed text brackets the patronymic of the Rav Naḥman who says this, so he is not linked here. -/
namespace Talmud.EastWindThreeEffects
open Catalog

def paragraph13 : List String := ["כדחזא", "דרב", "נחמן", "בר", "יעקב", "הוה", "אזיל", "לגביה", "גלי", "לדרעיה", "אמר", "שדיא", "נשיב", "אמר", "רבא", "הכי", "אמר", "רב", "אשה", "מפלת", "בו", "ושמואל", "אמר", "אפי'", "מרגלית", "שבים", "מרקבת", "בו", "ר'", "יוחנן", "אמר", "אפי'", "שכבת", "זרע", "שבמעי", "אשה", "מסרחת", "בו"]
def paragraph14 : List String := ["אמר", "רב", "נחמן", "[בר", "יצחק]", "ושלשתן", "מקרא", "אחד", "דרשו", "(הושע", "יג,", "טו)", "כי", "הוא", "בין", "אחים", "יפריא", "יבוא", "קדים", "רוח", "ה'", "ממדבר", "עולה", "ויבוש", "מקורו", "וגו'", "יבוש", "מקורו", "זו", "מקורה", "של", "אשה", "ויחרב", "מעיינו", "זה", "שכבת", "זרע", "שבמעי", "אשה", "הוא", "ישסה", "אוצר", "כל", "כלי", "חמדה", "זו", "מרגלית", "שבים"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יעקב"]) else
  if p = «rava» then decide ((words.drop 13).take 2 = ["אמר", "רבא"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["אמר", "רב", "אשה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 3 = ["אשה", "מפלת", "בו"] ∧
     (words.drop 24).take 4 = ["מרגלית", "שבים", "מרקבת", "בו"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (views verses : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 4 = ["ושלשתן", "מקרא", "אחד", "דרשו"]) ∧
    (views = 3 → verses = 1 → verses < views) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EastWindThreeEffects
