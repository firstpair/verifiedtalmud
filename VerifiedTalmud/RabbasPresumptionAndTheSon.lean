import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.DaughtersLiensAndTwoOxen
/-! 51b:9. For part of an acknowledged debt, assume reluctance to deny the entire claim in the creditor’s presence. Rabbi Eliezer ben Yaakov extends this reluctance to the son. On his reading neither admission is classed as voluntary restoration. Use the preceding finder exemption when full denial was possible yet the debtor admitted part. In this account the Rabbis allow that inference only against the son. -/
namespace Talmud.RabbasPresumptionAndTheSon
open Catalog

def words : List String := ["ר'", "אליעזר", "בן", "יעקב", "סבר", "ל\"ש", "בו", "ול\"ש", "בבנו", "אינו", "מעיז", "והילכך", "לאו", "משיב", "אבידה", "הוא", "ורבנן", "סברי", "בו", "הוא", "דאינו", "מעיז", "אבל", "בבנו", "מעיז", "ומדלא", "מעיז", "משיב", "אבידה", "הוא:"]
def context51bp7 : List String := ["כולהו", "טענתא", "נמי", "טענת", "אחרים", "והודאת", "עצמו", "נינהו", "אלא", "בדרבה", "קמיפלגי", "דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו"]
def context51bp1 : List String := ["הוא", "דאמר", "כרבי", "אליעזר", "בן", "יעקב", "דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "פעמים", "שאדם", "נשבע", "על", "טענת", "עצמו", "כיצד", "מנה", "לאביך", "בידי", "והאכלתיו", "פרס", "הרי", "זה", "נשבע", "וזה", "הוא", "שנשבע", "על", "טענת", "עצמו"]


def willingToDeny (extendsPresumption son : Bool) := son && !extendsPresumption
def swears (extendRule son : Bool) :=
  DaughtersLiensAndTwoOxen.oath (willingToDeny extendRule son) true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context51bp7.drop 11).take 2 = ["דאמר", "רבה"]) else
  if p = «eliezer-ben-yaakov-oath» then decide ((words.drop 1).take 3 = ["אליעזר", "בן", "יעקב"]) else
  false

theorem creditor (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «eliezer-ben-yaakov-oath» = true ∧
     (context51bp1.drop 19).take 5 = ["מנה", "לאביך", "בידי", "והאכלתיו", "פרס"] ∧
     (words.drop 5).take 6 = ["ל\"ש", "בו", "ול\"ש", "בבנו", "אינו", "מעיז"] ∧
     (words.drop 12).take 4 = ["לאו", "משיב", "אבידה", "הוא"]) ∧
    (swears true s = true ∧ swears false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem son (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «eliezer-ben-yaakov-oath» = true ∧
     (words.drop 16).take 9 = ["ורבנן", "סברי", "בו", "הוא", "דאינו", "מעיז", "אבל", "בבנו", "מעיז"] ∧
     (words.drop 27).take 3 = ["משיב", "אבידה", "הוא:"]) ∧
    (swears true s ≠ swears false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbasPresumptionAndTheSon
