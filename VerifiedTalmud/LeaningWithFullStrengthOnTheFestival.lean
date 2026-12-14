import VerifiedTalmud.Catalog
/-! 16b:14–16. The first flag says leaning requires full strength, the second that it is a Festival. Only leaning with full strength resembles use of the animal and so is forbidden on the Festival. The first flag says leaning requires full strength, the second that the purpose was to please the women. Work with consecrated animals would not be done to please them, so the account implies that full strength is not required. Abba Elazar, who told Rabbi Yosei, is left unnamed because the catalog entry Abba Elazar ben Gimel may be someone else. -/
namespace Talmud.LeaningWithFullStrengthOnTheFestival
open Catalog

def paragraph14 : List String := ["אמר", "רמי", "בר", "חמא", "שמע", "מינה", "סמיכה", "בכל", "כחו", "בעינן", "דאי", "ס\"ד", "לא", "בעינן", "בכל", "כחו", "מאי", "קא", "עביד", "ליסמוך"]
def paragraph15 : List String := ["מיתיבי", "(ויקרא", "א,", "ב)", "דבר", "אל", "בני", "ישראל", "וסמך", "בני", "ישראל", "סומכין", "ואין", "בנות", "ישראל", "סומכות", "רבי", "יוסי", "ור'", "(ישמעאל)", "[שמעון]", "אומרים", "בנות", "ישראל", "סומכות", "רשות"]
def paragraph16 : List String := ["אמר", "רבי", "יוסי", "סח", "לי", "אבא", "אלעזר", "פעם", "אחת", "היה", "לנו", "עגל", "של", "זבחי", "שלמים", "והביאנוהו", "לעזרת", "נשים", "וסמכו", "עליו", "נשים", "לא", "מפני", "שסמיכה", "בנשים", "אלא", "כדי", "לעשות", "נחת", "רוח", "לנשים", "ואי", "ס\"ד", "סמיכה", "בכל", "כחו", "בעינן", "משום", "נחת", "רוח", "דנשים", "עבדינן", "עבודה", "בקדשים", "אלא", "לאו", "ש\"מ", "לא", "בעינן", "בכל", "כחו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev isShevut (fullStrength onFestival : Bool) := fullStrength && onFestival
abbrev womenMayLean (fullStrength pleaseWomen : Bool) := pleaseWomen && !fullStrength

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 6 = ["אמר", "רמי", "בר", "חמא", "שמע", "מינה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 46).take 5 = ["אמר", "רבי", "יוסי", "סח", "לי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 4 = ["סמיכה", "בכל", "כחו", "בעינן"]) ∧
    (isShevut f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 72).take 5 = ["כדי", "לעשות", "נחת", "רוח", "לנשים"]) ∧
    (womenMayLean f true = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeaningWithFullStrengthOnTheFestival
