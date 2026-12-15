import VerifiedTalmud.Catalog
/-! 16a:6–8. The flags mark a ḥaver, complete sanctity and second tithe. At the lower pond, whose sanctity is complete, ḥaverim eat both lesser offerings and second tithe; amei ha’aretz never eat second tithe there. The upper pond was consecrated by the returnees from Babylonia without king or Urim VeTummim, so its sanctity is incomplete (second flag false); ḥaverim eat nothing sacred there. -/
namespace Talmud.TwoPondsOnTheMountOfOlives
open Catalog

def paragraph6 : List String := ["תא", "שמע", "אבא", "שאול", "אומר", "שני", "ביצעין", "היו", "בהר", "המשחה", "תחתונה", "ועליונה", "תחתונה", "נתקדשה", "בכל", "אלו", "עליונה", "לא", "נתקדשה", "בכל", "אלו", "אלא", "בעולי", "גולה", "שלא", "במלך", "ושלא", "באורים", "ותומים"]
def paragraph7 : List String := ["תחתונה", "שהיתה", "קדושתה", "גמורה", "עמי", "הארץ", "נכנסין", "לשם", "ואוכלין", "שם", "קדשים", "קלים", "אבל", "לא", "מעשר", "שני", "וחברים", "אוכלין", "שם", "קדשים", "קלים", "ומעשר", "שני"]
def paragraph8 : List String := ["עליונה", "שלא", "היתה", "קדושתה", "גמורה", "עמי", "הארץ", "היו", "נכנסין", "שם", "ואוכלין", "שם", "קדשים", "קלים", "אבל", "לא", "מעשר", "שני", "וחברים", "אין", "אוכלין", "שם", "לא", "קדשים", "קלים", "ולא", "מעשר", "שני", "ומפני", "מה", "לא", "קידשוה", "שאין", "מוסיפין", "על", "העיר", "ועל", "העזרות", "אלא", "במלך", "ונביא", "ואורים", "ותומים", "ובסנהדרין", "של", "ע\"א", "ובשתי", "תודות", "ובשיר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev eatsThere (isHaver completeSanctity isSecondTithe : Bool) := if isHaver then completeSanctity else !isSecondTithe

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 2).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (x c : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 45).take 7 = ["וחברים", "אוכלין", "שם", "קדשים", "קלים", "ומעשר", "שני"]) ∧
    (eatsThere true true x = true ∧ eatsThere false c true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 70).take 10 = ["וחברים", "אין", "אוכלין", "שם", "לא", "קדשים", "קלים", "ולא", "מעשר", "שני"]) ∧
    (eatsThere true false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TwoPondsOnTheMountOfOlives
