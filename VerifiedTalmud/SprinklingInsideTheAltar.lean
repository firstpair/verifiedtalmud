import VerifiedTalmud.Catalog
/-! 58b:3–4. Assume one application on each of the four corners, as the Mishnah describes before this line, and add the seven on its top. A true flag marks the Yom Kippur rite, for which the verse “he shall go out to the altar” is needed; the false case is the bull for a communal error. -/
namespace Talmud.SprinklingInsideTheAltar
open Catalog

def paragraph3 : List String := ["ועל", "כולן", "היה", "נותן", "מלמטה", "למעלה", "חוץ", "מזו", "שהיתה", "לפניו", "שהיה", "נותן", "מלמעלה", "למטה", "הזה", "על", "טהרו", "של", "מזבח", "שבע", "פעמים", "ושירי", "הדם", "היה", "שופך", "על", "יסוד", "מערבי", "של", "מזבח", "החיצון", "ושל", "מזבח", "החיצון", "היה", "שופך", "אל", "יסוד", "דרומי", "אלו", "ואלו", "מתערבין", "באמה", "ויוצאין", "לנחל", "קדרון", "ונמכרין", "לגננין", "לזבל", "ומועלין", "בהן"]
def paragraph4 : List String := ["גמ׳", "תנו", "רבנן", "ויצא", "אל", "המזבח", "מה", "תלמוד", "לומר", "אמר", "רבי", "נחמיה", "לפי", "שמצינו", "בפר", "הבא", "על", "כל", "המצות", "שכהן", "עומד", "חוץ", "למזבח", "ומזה", "על", "הפרוכת", "בשעה", "שהוא", "מזה", "יכול", "אף", "זה", "כן"]

def words : List String := paragraph3 ++ paragraph4
abbrev standsOutside (thisBull : Bool) := !thisBull

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 61).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (c t : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 14).take 7 = ["הזה", "על", "טהרו", "של", "מזבח", "שבע", "פעמים"]) ∧
    (c = 4 → t = 7 → c + t = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 70).take 7 = ["שכהן", "עומד", "חוץ", "למזבח", "ומזה", "על", "הפרוכת"]) ∧
    (standsOutside b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SprinklingInsideTheAltar
