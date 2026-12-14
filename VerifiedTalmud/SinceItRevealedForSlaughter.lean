import VerifiedTalmud.Catalog
/-! 7b:17–19. The first flag marks the inference “since the Torah revealed it for slaughter, it revealed it for all rites”, the second a derivation from the verse “This is the law of the burnt offering”. Rav Safra uses the first. Rav Ashi rejects the inference and derives the rule from the verse. Without either source the other rites would not be shown indispensable. -/
namespace Talmud.SinceItRevealedForSlaughter
open Catalog

def paragraph17 : List String := ["אלא", "אמר", "רב", "ספרא", "וזבחת", "פסח", "לכדרב", "נחמן", "שמור", "את", "חדש", "האביב", "למצוה", "בשינוי", "קודש", "ואמרתם", "זבח", "פסח", "בשינוי", "בעלים", "למצוה", "הוא", "לעכב", "בין", "הכא", "והכא"]
def paragraph18 : List String := ["ואשכחן", "זביחה", "שאר", "עבודות", "מנלן", "הואיל", "וגלי", "גלי"]
def paragraph19 : List String := ["רב", "אשי", "אמר", "הואיל", "וגלי", "גלי", "לא", "אמרינן", "אלא", "[עבודות]", "מנלן", "דכתיב", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "וגו'"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev otherRitesIndispensable (sinceRevealed verseOlah : Bool) : Bool := sinceRevealed || verseOlah

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רב", "ספרא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["לכדרב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 34).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 8 = ["ואשכחן", "זביחה", "שאר", "עבודות", "מנלן", "הואיל", "וגלי", "גלי"]) ∧
    (otherRitesIndispensable true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 49).take 4 = ["זאת", "התורה", "לעולה", "ולמנחה"]) ∧
    (otherRitesIndispensable false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SinceItRevealedForSlaughter
