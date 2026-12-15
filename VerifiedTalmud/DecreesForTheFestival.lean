import VerifiedTalmud.Catalog
/-! 124a:13–16. First flag: the act prepares food; second: it is forbidden on Shabbat; third: a decree applies the Shabbat rule to the Festival. Dropping fruit through a skylight is permitted on a Festival though forbidden on Shabbat. The same flags. If the only difference between a Festival and Shabbat is food preparation, everything else forbidden on Shabbat is forbidden on the Festival; Rav Pappa resolves the contradiction in 124a:20 as a dispute of Beit Shammai and Beit Hillel. -/
namespace Talmud.DecreesForTheFestival
open Catalog

def paragraph13 : List String := ["והא", "דתנן", "אין", "סומכין", "את", "הקדירה", "בבקעת", "וכן", "בדלת", "והא", "בקעת", "דביום", "טוב", "דבר", "שמלאכתו", "להיתר", "הוא", "אלמא", "דבר", "שמלאכתו", "להיתר", "בין", "לצורך", "גופו", "בין", "לצורך", "מקומו", "אסור", "התם", "מאי", "טעמא", "כיון", "דבשבת", "דבר", "שמלאכתו", "לאיסור", "הוא", "גזירה", "יו\"ט", "אטו", "שבת"]
def paragraph14 : List String := ["וכי", "תימא", "שבת", "גופיה", "תישתרי", "דהא", "דבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "ולצורך", "מקומו", "שרי", "הני", "מילי", "היכא", "דאיכא", "תורת", "כלי", "עליו", "היכא", "דליכא", "תורת", "כלי", "עליו", "לא"]
def paragraph15 : List String := ["ומי", "גזרינן", "והתנן", "משילין", "פירות", "דרך", "ארובה", "ביום", "טוב", "אבל", "לא", "בשבת"]
def paragraph16 : List String := ["ומי", "לא", "גזרינן", "והתנן", "אין", "בין", "יו\"ט", "לשבת", "אלא", "אוכל", "נפש", "בלבד"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev permittedOnFestival (foodPrep forbiddenOnShabbat decree : Bool) : Bool := foodPrep || !(forbiddenOnShabbat && decree)

theorem textualCase (s d : Bool) :
    ((words.drop 71).take 9 = ["משילין", "פירות", "דרך", "ארובה", "ביום", "טוב", "אבל", "לא", "בשבת"]) ∧
    (permittedOnFestival false true false = true ∧ permittedOnFestival true s d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 88).take 4 = ["אלא", "אוכל", "נפש", "בלבד"]) ∧
    (permittedOnFestival false true true = false ∧ permittedOnFestival false false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DecreesForTheFestival
