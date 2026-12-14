import VerifiedTalmud.Catalog
/-! 16b:8–9. Light is Torah, joy a festival and gladness circumcision. Honor follows in the next paragraph. Three terms were interpreted before. Rabbi Eliezer the Great specifies the tefillin of the head. -/
namespace Talmud.LightJoyGladnessHonor
open Catalog

def paragraph8 : List String := ["(אסתר", "ח,", "טז)", "ליהודים", "היתה", "אורה", "ושמחה", "וששון", "ויקר", "אמר", "רב", "יהודה", "אורה", "זו", "תורה", "וכן", "הוא", "אומר", "(משלי", "ו,", "כג)", "כי", "נר", "מצוה", "ותורה", "אור", "שמחה", "זה", "יום", "טוב", "וכן", "הוא", "אומר", "(דברים", "טז,", "יד)", "ושמחת", "בחגך", "ששון", "זו", "מילה", "וכן", "הוא", "אומר", "(תהלים", "קיט,", "קסב)", "שש", "אנכי", "על", "אמרתך"]
def paragraph9 : List String := ["ויקר", "אלו", "תפלין", "וכן", "הוא", "אומר", "(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "כי", "שם", "ה'", "נקרא", "עליך", "ויראו", "ממך", "ותניא", "רבי", "אליעזר", "הגדול", "אומר", "אלו", "תפלין", "שבראש"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 73).take 2 = ["אליעזר", "הגדול"]) else
  false

theorem textualCase (l j g : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 3 = ["אורה", "זו", "תורה"] ∧
     (words.drop 26).take 4 = ["שמחה", "זה", "יום", "טוב"] ∧
     (words.drop 38).take 3 = ["ששון", "זו", "מילה"]) ∧
    (l = 1 → j = 1 → g = 1 → l + j + g = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f h : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 51).take 3 = ["ויקר", "אלו", "תפלין"]) ∧
    (f = 3 → h = 1 → f + h = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LightJoyGladnessHonor
