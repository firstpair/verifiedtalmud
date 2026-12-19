import VerifiedTalmud.Catalog
/-! 74b:4. In the general clause cited to explain Rava’s comparison, either listed reason for divorce independently triggers the stated restriction on remarriage. Treat these as grounds, without determining whether the rumor was true. Rabbi Meir at 74b:5 singles out vows needing investigation by a sage. Rabbi Elazar at 74b:6 covers both, explaining the restriction on the former by reference to the latter. Compare the resulting coverage only. -/
namespace Talmud.VowsAndTheScopeOfNoReturn
open Catalog

def words : List String := ["מאי", "היא", "דתנן", "המוציא", "את", "אשתו", "משום", "נדר", "לא", "יחזיר", "משום", "שם", "רע", "לא", "יחזיר"]

def context74bp3 : List String := ["והתניא", "אצל", "חכם", "והתירה", "אצל", "רופא", "וריפא", "אותה", "אינה", "מקודשת", "אמר", "רבא", "לא", "קשיא", "הא", "רבי", "מאיר", "הא", "רבי", "אלעזר", "הא", "ר\"מ", "דאמר", "אדם", "רוצה", "שתתבזה", "אשתו", "בבית", "דין", "הא", "ר\"א", "דאמר", "אין", "אדם", "רוצה", "שתתבזה", "אשתו", "בב\"ד"]
def context74bp5 : List String := ["רבי", "יהודה", "אומר", "כל", "נדר", "שידעו", "בו", "רבים", "לא", "יחזיר", "לא", "ידעו", "בו", "רבים", "יחזיר", "רבי", "מאיר", "אומר", "כל", "נדר", "שצריך", "חקירת", "חכם", "לא", "יחזיר", "ושאינו", "צריך", "חקירת", "חכם", "יחזיר"]
def context74bp6 : List String := ["(רבי", "אלעזר", "אומר", "אחד", "צריך", "ואחד", "אינו", "צריך", "לא", "יחזיר)", "אמר", "רבי", "אלעזר", "לא", "אסרו", "צריך", "אלא", "מפני", "שאינו", "צריך", "מאי", "טעמא", "דרבי", "יהודה", "דכתיב"]
def barred (vow rumor : Bool) := vow || rumor
def vowBar (investigation safeguard : Bool) := investigation || safeguard
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context74bp3.drop 10).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-meir» then decide ((context74bp5.drop 15).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context74bp6.drop 10).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (v r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 12 = ["המוציא", "את", "אשתו", "משום", "נדר", "לא", "יחזיר", "משום", "שם", "רע", "לא", "יחזיר"]) ∧
    (barred v r = barred r v ∧ (barred v r = false ↔ v = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

theorem consequence (inquiry : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 6).take 4 = ["משום", "נדר", "לא", "יחזיר"]) ∧
    (((context74bp5.drop 18).take 7 = ["כל", "נדר", "שצריך", "חקירת", "חכם", "לא", "יחזיר"] ∧ (context74bp6.drop 13).take 7 = ["לא", "אסרו", "צריך", "אלא", "מפני", "שאינו", "צריך"]) ∧ (vowBar inquiry false ≠ vowBar inquiry true ↔ inquiry = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases inquiry <;> decide

end Talmud.VowsAndTheScopeOfNoReturn
