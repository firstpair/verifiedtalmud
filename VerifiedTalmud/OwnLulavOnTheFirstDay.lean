import VerifiedTalmud.Catalog
/-! 41b:4–5. The first flag marks the first day of the Festival, the second that the lulav is his own. On the other days of the Festival another person’s lulav suffices. Rabbi Yose of the mishna is the Tanna. “For yourselves” excludes a borrowed or stolen lulav; one given outright as a gift counts as his own. The first argument of countsAsOwn marks a purchase. -/
namespace Talmud.OwnLulavOnTheFirstDay
open Catalog

def paragraph4 : List String := ["מתני׳", "י\"ט", "הראשון", "של", "חג", "שחל", "להיות", "בשבת", "כל", "העם", "מוליכין", "את", "לולביהן", "לבית", "הכנסת", "למחרת", "משכימין", "ובאין", "כל", "אחד", "ואחד", "מכיר", "את", "שלו", "ונוטלו", "מפני", "שאמרו", "חכמים", "אין", "אדם", "יוצא", "ידי", "חובתו", "ביום", "טוב", "הראשון", "בלולבו", "של", "חבירו", "ושאר", "ימות", "החג", "אדם", "יוצא", "ידי", "חובתו", "בלולבו", "של", "חבירו", "רבי", "יוסי", "אומר", "יום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת", "ושכח", "והוציא", "את", "הלולב", "לרשות", "הרבים", "פטור", "מפני", "שהוציאו", "ברשות:"]
def paragraph5 : List String := ["גמ׳", "מנה\"מ", "דת\"ר", "(ויקרא", "כג,", "מ)", "ולקחתם", "שתהא", "לקיחה", "ביד", "כל", "אחד", "ואחד", "לכם", "משלכם", "להוציא", "את", "השאול", "ואת", "הגזול", "מכאן", "אמרו", "חכמים", "אין", "אדם", "יוצא", "ידי", "חובתו", "בי\"ט", "הראשון", "של", "חג", "בלולבו", "של", "חבירו", "אלא", "אם", "כן", "נתנו", "לו", "במתנה"]

def words : List String := paragraph4 ++ paragraph5
abbrev fulfills (firstDay own : Bool) := !firstDay || own
abbrev countsAsOwn (bought gift : Bool) := bought || gift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 49).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 36).take 6 = ["בלולבו", "של", "חבירו", "ושאר", "ימות", "החג"]) ∧
    (fulfills f o = false ↔ (f = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 105).take 6 = ["אלא", "אם", "כן", "נתנו", "לו", "במתנה"]) ∧
    (fulfills true (countsAsOwn false g) = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.OwnLulavOnTheFirstDay
