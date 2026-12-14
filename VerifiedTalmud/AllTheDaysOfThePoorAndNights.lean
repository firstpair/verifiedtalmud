import VerifiedTalmud.Catalog
/-! 146a:1–2. Rabbi Yehoshua ben Levi explains with Shmuel: a change of routine is the beginning of illness, so even the festive meal harms the poor. The first flag marks a poor man; the second a change of routine. Ben Sira says that the nights of the poor are bad as well: his roof is lowest and his vineyard highest. The definition does not depend on the hour, only on poverty or a change of routine. -/
namespace Talmud.AllTheDaysOfThePoorAndNights
open Catalog

def paragraph1 : List String := ["ואמר", "ר'", "יהושע", "בן", "לוי", "כל", "ימי", "עני", "רעים", "והא", "איכא", "שבתות", "וימים", "טובים", "כדשמואל", "דאמר", "שמואל", "שנוי", "וסת", "תחלת", "חולי"]
def paragraph2 : List String := ["כתיב", "בספר", "בן", "סירא", "כל", "ימי", "עני", "רעים", "בן", "סירא", "אומר", "אף", "לילות", "בשפל", "גגים", "גגו", "ממטר", "גגים", "לגגו", "ברום", "הרים", "כרמו", "מעפר", "כרמו", "לכרמים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev badTime (poor routineChanged : Bool) := poor || routineChanged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 5 = ["ואמר", "ר'", "יהושע", "בן", "לוי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["דאמר", "שמואל"]) else
  if p = «ben-sira» then decide ((words.drop 29).take 3 = ["בן", "סירא", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 17).take 4 = ["שנוי", "וסת", "תחלת", "חולי"]) ∧
    (badTime true c = true ∧ badTime false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 29).take 5 = ["בן", "סירא", "אומר", "אף", "לילות"]) ∧
    (badTime p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AllTheDaysOfThePoorAndNights
