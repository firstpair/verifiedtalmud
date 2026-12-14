import VerifiedTalmud.Catalog
/-! 149a:12–13. Rav Naḥman cites Rabba bar Avuh: one is likely to remove loose hairs with it. The answer refers the stricter teaching to a metal mirror whether or not it is fixed. The first flag marks Shabbat. The prohibition does not depend on it. -/
namespace Talmud.MetalMirrorAndImages
open Catalog

def paragraph12 : List String := ["הכא", "במראה", "של", "מתכת", "עסקינן", "וכדרב", "נחמן", "אמר", "רבה", "בר", "אבוה", "דא\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "מפני", "מה", "אמרו", "מראה", "של", "מתכת", "אסורה", "מפני", "שאדם", "עשוי", "להשיר", "בה", "נימין", "המדולדלין"]
def paragraph13 : List String := ["תנו", "רבנן", "כתב", "המהלך", "תחת", "הצורה", "ותחת", "הדיוקנאות", "אסור", "לקרותו", "בשבת", "ודיוקנא", "עצמה", "אף", "בחול", "אסור", "להסתכל", "בה", "משום", "שנאמר", "(ויקרא", "יט,", "ד)", "אל", "תפנו", "אל", "האלילים", "מאי", "תלמודא", "אמר", "רבי", "חנין", "אל", "תפנו", "אל", "מדעתכם:"]

def words : List String := paragraph12 ++ paragraph13
abbrev mirrorForbidden (metal fixedInWall : Bool) := metal
abbrev mayLook (shabbat image : Bool) := !image

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 5 = ["נחמן", "אמר", "רבה", "בר", "אבוה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 8).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 24).take 7 = ["מפני", "שאדם", "עשוי", "להשיר", "בה", "נימין", "המדולדלין"]) ∧
    (mirrorForbidden true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 42).take 7 = ["ודיוקנא", "עצמה", "אף", "בחול", "אסור", "להסתכל", "בה"]) ∧
    (mayLook s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MetalMirrorAndImages
