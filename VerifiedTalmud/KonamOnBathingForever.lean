import VerifiedTalmud.Catalog
/-! 80a:1–2. The first flag marks a vow that afflicts her, the second Rabbi Yosei’s view. Either way she suffers: if she bathes the benefit is forbidden, if she does not she becomes unkempt, so it is a vow of affliction. The flags are as before. Rabbi Yosei of the Mishnah is taken to be Rabbi Yosei ben Ḥalafta. The Gemara says the mishna should have read: this condition involves no affliction, so on his view the husband may not nullify it. -/
namespace Talmud.KonamOnBathingForever
open Catalog

def paragraph1 : List String := ["ואלא", "דאמרה", "קונם", "הנאת", "רחיצה", "עלי", "לעולם", "אם", "ארחץ", "משום", "הכי", "מיפר", "לה", "דהיכי", "תעביד", "תרחץ", "מתסרא", "הנאת", "רחיצה", "עלה", "לא", "תרחץ", "אית", "לה", "ניוולא", "ורבי", "יוסי", "סבר", "אפשר", "דלא", "רחצה", "ולניוול", "לא", "חיישינן"]
def paragraph2 : List String := ["אי", "הכי", "ליתני", "הכי", "רבי", "יוסי", "אומר", "תנאי", "זה", "אין", "בו", "ענוי", "נפש"]

def words : List String := paragraph1 ++ paragraph2
abbrev husbandMayNullify (afflicts followsYosei : Bool) : Bool := afflicts && !followsYosei

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 4 = ["משום", "הכי", "מיפר", "לה"]) ∧
    (husbandMayNullify true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 9 = ["רבי", "יוסי", "אומר", "תנאי", "זה", "אין", "בו", "ענוי", "נפש"]) ∧
    (husbandMayNullify a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KonamOnBathingForever
