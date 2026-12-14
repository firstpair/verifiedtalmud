import VerifiedTalmud.Catalog
/-! 37a:1–2. Rabbi Yosei HaḤorem cites “yad yemino”; the other tanna answers that the right hand is called yad only with the qualifier “yemino”. The flags mark the word yad and the qualifier. Rabbi Yosei HaḤorem has no catalog entry and is left unnamed. Rabbi Natan: as writing is with the right hand, so is binding, and therefore the tefillin are placed on the left. The first flag marks tying (otherwise placing), the second writing with the right; the result is true for the right hand. -/
namespace Talmud.WritingHandBindsTheTefillin
open Catalog

def paragraph1 : List String := ["רבי", "יוסי", "החורם", "אומר", "מצינו", "ימין", "שנקרא", "יד", "שנאמר", "(בראשית", "מח,", "יז)", "וירא", "יוסף", "כי", "ישית", "אביו", "יד", "ימינו", "ואידך", "יד", "ימינו", "איקרי", "יד", "סתמא", "לא", "איקרי"]
def paragraph2 : List String := ["ר'", "נתן", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(דברים", "ו,", "ח)", "וקשרתם", "וכתבתם", "מה", "כתיבה", "בימין", "אף", "קשירה", "בימין", "וכיון", "דקשירה", "בימין", "הנחה", "בשמאל", "היא", "ור'", "יוסי", "החורם", "הנחה", "דבשמאל", "מנא", "ליה", "נפקא", "ליה", "מהיכא", "דנפקא", "ליה", "לר'", "נתן"]

def words : List String := paragraph1 ++ paragraph2
abbrev isRightHand (yadWord yeminoQualifier : Bool) := yadWord && yeminoQualifier
abbrev handFor (tying writingRight : Bool) : Bool := if tying then writingRight else !writingRight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 27).take 5 = ["ר'", "נתן", "אומר", "אינו", "צריך"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 4 = ["מצינו", "ימין", "שנקרא", "יד"]) ∧
    (isRightHand true q = q ∧ isRightHand false q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 40).take 6 = ["מה", "כתיבה", "בימין", "אף", "קשירה", "בימין"]) ∧
    (handFor true w = w ∧ handFor false w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WritingHandBindsTheTefillin
