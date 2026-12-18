import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:14–16. Rabbi Akiva reports the encounter related to him by Rabbi Yishmael ben Luga. From now on it is forbidden to disparage the House of Avtinas. -/
namespace Talmud.TheElderWithTheIncenseScroll
open Catalog

def paragraph14 : List String := ["אמר", "ר'", "עקיבא", "(פעם", "אחת)", "סח", "לי", "ר'", "ישמעאל", "בן", "לוגא", "פעם", "אחת", "יצאתי", "אני", "ואחד", "מבני", "בניהם", "לשדה", "ללקט", "עשבים", "וראיתי", "(ששחק", "ובכה)", "אמרתי", "לו", "מפני", "מה", "בכית", "אמר", "לי", "כבוד", "אבותי", "נזכרתי", "ומפני", "מה", "שחקת", "אמר", "לי", "שעתיד", "הקב\"ה", "להחזירה", "לנו", "ומפני", "מה", "נזכרת", "אמר", "לי", "מעלה", "עשן", "כנגדי", "הראהו", "לי", "אמר", "לי", "שבועה", "היא", "בידינו", "שאין", "מראין", "אותו", "לכל", "אדם"]
def paragraph15 : List String := ["אמר", "ר'", "יוחנן", "בן", "נורי", "פעם", "אחת", "מצאתי", "זקן", "א'", "ומגילת", "סממנין", "בידו", "אמרתי", "לו", "מאין", "אתה", "אמר", "לי", "מבית", "אבטינס", "אני", "ומה", "בידך", "אמר", "לי", "מגילת", "סממנין", "הראהו", "לי", "אמר", "לי", "כל", "זמן", "שבית", "אבא", "היו", "קיימין", "לא", "היו", "מוסרין", "אותו", "לכל", "אדם", "ועכשיו", "הרי", "הוא", "לך", "והזהר", "בה", "וכשבאתי", "וסחתי", "דברי", "לפני", "ר\"ע", "אמר", "לי", "מעתה", "אסור", "לספר", "בגנותן", "של", "אלו"]
def paragraph16 : List String := ["מכאן", "אמר", "בן", "עזאי", "בשמך", "יקראוך", "ובמקומך", "יושיבוך"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayDisparage (afterRevelation : Bool) : Bool := !afterRevelation
abbrev tellers (p : Person) : Bool := decide (p = «rabbi-yohanan-b-nuri») || decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 64).take 4 = ["ר'", "יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 1).take 2 = ["ר'", "עקיבא"]) else
  if p = «rabbi-yishmael-b-luga» then decide ((words.drop 7).take 4 = ["ר'", "ישמעאל", "בן", "לוגא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-luga» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 6 = ["סח", "לי", "ר'", "ישמעאל", "בן", "לוגא"]) ∧
    (tellers «rabbi-akiva» = true ∧ mayDisparage true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 120).take 5 = ["מעתה", "אסור", "לספר", "בגנותן", "של"]) ∧
    (tellers «rabbi-yohanan-b-nuri» = true ∧ mayDisparage true = false ∧ mayDisparage false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheElderWithTheIncenseScroll
