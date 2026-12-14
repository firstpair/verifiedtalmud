import VerifiedTalmud.Catalog
/-! 19a:10–12. The first flag says the time is after the Jerusalem enactment, the second that the place is Tzippori under Rabbi Yosei’s restoration. Before the enactment the mourners stood whatever the place; after it, outside Tzippori, the people stand and the mourners pass. Rami bar Abba reports that Rabbi Yosei restored the original custom in Tzippori, so there the mourners stand whether or not the enactment would otherwise apply. Rabbi Yosei of Tzippori is taken to be the Tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.MournersLineRestoredInTzippori
open Catalog

def paragraph10 : List String := ["ת\"ר", "בראשונה", "היו", "אבלים", "עומדין", "וכל", "העם", "עוברין", "והיו", "ב'", "משפחות", "בירושלים", "מתגרות", "זו", "בזו", "זאת", "אומרת", "אני", "עוברת", "תחלה", "וזאת", "אומרת", "אני", "עוברת", "תחלה", "התקינו", "שיהא", "העם", "עומדין", "ואבלים", "עוברין:"]
def paragraph11 : List String := ["(חזר", "והלך", "וסיפר", "סימן):"]
def paragraph12 : List String := ["אמר", "רמי", "בר", "אבא", "החזיר", "רבי", "יוסי", "את", "הדבר", "ליושנו", "בציפורי", "שיהיו", "אבלים", "עומדין", "וכל", "העם", "עוברין", "ואמר", "רמי", "בר", "אבא", "התקין", "רבי", "יוסי", "בציפורי", "שלא", "תהא", "אשה", "מהלכת", "בשוק", "ובנה", "אחריה", "משום", "מעשה", "שהיה", "ואמר", "רמי", "בר", "אבא", "התקין", "ר'", "יוסי", "בציפורי", "שיהיו", "נשים", "מספרות", "בבית", "הכסא", "משום", "ייחוד"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev mournersStand (afterEnactment inTzippori : Bool) : Bool := !afterEnactment || inTzippori

def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((words.drop 35).take 5 = ["אמר", "רמי", "בר", "אבא", "החזיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 39).take 3 = ["החזיר", "רבי", "יוסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rami-b-abba» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 5 = ["התקינו", "שיהא", "העם", "עומדין", "ואבלים"]) ∧
    (mournersStand true false = false ∧ mournersStand false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rami-b-abba» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 7 = ["החזיר", "רבי", "יוסי", "את", "הדבר", "ליושנו", "בציפורי"]) ∧
    (mournersStand a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MournersLineRestoredInTzippori
