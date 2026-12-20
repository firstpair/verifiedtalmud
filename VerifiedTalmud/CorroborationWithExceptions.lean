import VerifiedTalmud.Catalog
/-! 11b:9. Compare the baraita with Rav Giddel’s report in Shmuel’s name. Restrict the model to the case under discussion. An intervening night without relations or a change of appearance already blocks continuity. In the discussion initiated by Rabbi Yona and Rava, test when an established change would be an independent reason to end the earlier attribution. This calculation presupposes that the change can be assessed. -/
namespace Talmud.CorroborationWithExceptions
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "בד\"א", "שלא", "פסקה", "מחמת", "תשמיש", "וראתה", "שלא", "מחמת", "תשמיש"]
def context11bp5 : List String := ["אמר", "רב", "גידל", "אמר", "שמואל", "לא", "שנו", "אלא", "שלא", "פסקה", "מחמת", "תשמיש", "וראתה", "שלא", "מחמת", "תשמיש", "אבל", "פסקה", "מחמת", "תשמיש", "וראתה", "טמאה"]
def context11bp6 : List String := ["עבר", "לילה", "אחת", "בלא", "תשמיש", "וראתה", "טמאה", "נשתנו", "מראה", "דמים", "שלה", "טמאה", "מתיב", "ר'", "יונה", "ובתולה", "שדמיה", "טהורים", "אמאי", "תשמש", "בעדים", "דדילמא", "נשתנו", "מראה", "דמים", "שלה"]
def context11bp7 : List String := ["אמר", "רבא", "אימא", "רישא", "חוץ", "מן", "הנדה", "והיושבת", "על", "דם", "טוהר", "הוא", "דלא", "בעיא", "בדיקה", "אבל", "בתולה", "שדמיה", "טהורין", "בעיא", "בדיקה", "אלא", "קשיין", "אהדדי"]
def context11bp10 : List String := ["אבל", "פסקה", "מחמת", "תשמיש", "וראתה", "טמאה", "עבר", "לילה", "אחת", "בלא", "תשמיש", "וראתה", "טמאה", "נשתנו", "מראה", "דמים", "שלה", "טמאה"]


def retained (ceased breakNight changed : Bool) := !ceased && !breakNight && !changed

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((context11bp5.drop 0).take 3 = ["אמר", "רב", "גידל"]) else
  if p = «shmuel-(amora)» then decide ((context11bp5.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yonah» then decide ((context11bp6.drop 12).take 3 = ["מתיב", "ר'", "יונה"]) else
  if p = «rava» then decide ((context11bp7.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem interruption (b c : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context11bp10.drop 6).take 7 = ["עבר", "לילה", "אחת", "בלא", "תשמיש", "וראתה", "טמאה"] ∧
     (context11bp10.drop 13).take 5 = ["נשתנו", "מראה", "דמים", "שלה", "טמאה"] ∧
     (words.drop 4).take 8 = ["שלא", "פסקה", "מחמת", "תשמיש", "וראתה", "שלא", "מחמת", "תשמיש"]) ∧
    (retained true b c ≠ retained false b c ↔ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem change (e b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rava» = true ∧
     (context11bp10.drop 6).take 7 = ["עבר", "לילה", "אחת", "בלא", "תשמיש", "וראתה", "טמאה"] ∧
     (context11bp10.drop 13).take 5 = ["נשתנו", "מראה", "דמים", "שלה", "טמאה"] ∧
     (words.drop 0).take 3 = ["תניא", "נמי", "הכי"]) ∧
    (retained e b true ≠ retained e b false ↔ e = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.CorroborationWithExceptions
