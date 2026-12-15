import VerifiedTalmud.Catalog
/-! 25a:10–11. Rabbi Yoḥanan (reported by Rabbi Yaakov, whose patronymic is not given): one may heal with anything except the wood of an asherah, even in danger. The first flag marks danger, the second asherah wood. Rabbi Eliezer: “with all your soul” and “with all your might” together teach that one gives even life rather than serve idols. Without danger nothing forbidden is permitted. -/
namespace Talmud.HealingWithAnythingButAsherahWood
open Catalog

def paragraph10 : List String := ["א\"ר", "יעקב", "א\"ר", "יוחנן", "בכל", "מתרפאין", "חוץ", "מעצי", "אשירה", "היכי", "דמי", "אי", "נימא", "דאיכא", "סכנה", "אפילו", "עצי", "אשירה", "נמי", "ואי", "דליכא", "סכנה", "אפילו", "כל", "איסורין", "שבתורה", "נמי", "לא"]
def paragraph11 : List String := ["לעולם", "דאיכא", "סכנה", "ואפי'", "הכי", "עצי", "אשירה", "לא", "דתניא", "ר'", "אליעזר", "אומר", "אם", "נאמר", "(דברים", "ו,", "ה)", "בכל", "נפשך", "למה", "נאמר", "בכל", "מאודך", "ואם", "נאמר", "בכל", "מאודך", "למה", "נאמר", "בכל", "נפשך"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayHeal (danger idolWood : Bool) : Bool := danger && !idolWood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 37).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 5 = ["בכל", "מתרפאין", "חוץ", "מעצי", "אשירה"]) ∧
    (mayHeal true false = true ∧ mayHeal d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 47).take 4 = ["למה", "נאמר", "בכל", "מאודך"]) ∧
    (mayHeal false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HealingWithAnythingButAsherahWood
