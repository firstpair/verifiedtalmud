import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:3–4, 15b:5, 15b:9–10, 15b:11–12, 15b:13–14. Elazar bar Tzadok’s account of Yoḥanan the Ḥorani gives the history of the jar. Blockage by sediment leaves an originally pierced vessel acceptable even under the stricter test. Assume the stricter standard is followed. A possible difference from customary practice in the pupil’s school requires that the school actually used its own ruling. Use Rabbi Yehoshua’s narrower condition for mamzer status. A distinct objection by analogy with a widow can still be raised where no court death penalty applies. Use the report of High Priests among the descendants of Beit Tzevo’im and Beit Kofai. Either witness counters a blanket disqualification. Extending this to remarriage to a divorcée requires a further comparison. Hold the wider reach of the other prohibition fixed. The widow’s own loss of status can defeat the analogy. The reply separates testimony about children from a general ruling on the co-wives. -/
namespace Talmud.TheOliveJarAndTwoFamilies
open Catalog

def paragraph3 : List String := ["באתי", "והודעתי", "את", "אבא", "אמר", "לי", "לך", "ואמור", "לו", "חבית", "נקובה", "היתה", "אלא", "שסתמוה", "שמרים", "ותנן", "חבית", "של", "זיתים", "מגולגלים", "בית", "שמאי", "אומרים", "אין", "צריכה", "לנקב"]
def paragraph4 : List String := ["ובית", "הלל", "אומרים", "צריכה", "לנקב", "ומודים", "שאם", "ניקבה", "וסתמוה", "שמרים", "שהיא", "טהורה"]
def paragraph5 : List String := ["ואע\"פ", "שתלמיד", "שמאי", "היה", "כל", "מעשיו", "לא", "עשה", "אלא", "כדברי", "ב\"ה", "אי", "אמרת", "בשלמא", "עשו", "היינו", "רבותיה", "אלא", "אי", "אמרת", "לא", "עשו", "מאי", "רבותיה"]
def paragraph9 : List String := ["הא", "אמר", "ר'", "יהושע", "אין", "ממזר", "אלא", "מחייבי", "מיתות", "בית", "דין", "נהי", "נמי", "דממזר", "לא", "הוי", "פגום", "מיהו", "הוי"]
def paragraph10 : List String := ["מק\"ו", "מאלמנה", "מה", "אלמנה", "שאין", "איסורה", "נוהג", "בכל", "בנה", "פגום", "זו", "שאיסורה", "שוה", "בכל", "כו'"]
def paragraph11 : List String := ["קבעו", "מיניה", "צרות", "וקפשיט", "ליה", "בני", "צרות", "תרתי", "קא", "בעי", "מיניה", "צרות", "מאי", "ואם", "תמצי", "לומר", "צרות", "כבית", "הלל", "בני", "צרות", "דבית", "הלל", "לב\"ש", "מהו"]
def paragraph12 : List String := ["למאי", "נפקא", "מינה", "למיפשט", "ולד", "מחזיר", "גרושתו", "לבית", "הלל"]
def paragraph13 : List String := ["מי", "קאמרינן", "קל", "וחומר", "ומה", "אלמנה", "לכהן", "גדול", "שאין", "איסורה", "שוה", "בכל", "בנה", "פגום", "זו", "שאיסורה", "שוה", "בכל", "אינו", "דין", "שבנה", "פגום"]
def paragraph14 : List String := ["או", "דלמא", "איכא", "למיפרך", "מה", "לאלמנה", "שהיא", "עצמה", "מתחללת", "ואמר", "להו", "צרות", "מתיירא", "אני"]
def context15bp2 : List String := ["ת\"ש", "דא\"ר", "אלעזר", "בר", "צדוק", "כשהייתי", "לומד", "תורה", "אצל", "ר'", "יוחנן", "החורני", "ראיתי", "שהיה", "אוכל", "פת", "חריבה", "במלח", "בשני", "בצורת", "באתי", "והודעתי", "את", "אבא", "אמר", "לי", "הולך", "לו", "זיתים", "והולכתי", "לו", "ראה", "אותן", "שהן", "לחין", "אמר", "לי", "אין", "אני", "אוכל", "זיתים"]
def context15bp7 : List String := ["אבל", "אני", "מעיד", "לכם", "על", "שתי", "משפחות", "גדולות", "שהיו", "בירושלים", "משפחת", "בית", "צבועים", "מבן", "עכמאי", "ומשפחת", "בית", "קופאי", "מבן", "מקושש", "שהם", "בני", "צרות", "ומהם", "כהנים", "גדולים", "ושמשו", "על", "גבי", "המזבח"]
def context16ap1 : List String := ["בני", "צרות", "אני", "מעיד", "לכם"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def acceptable (requiresHole openNow sealedBySediment : Bool) :=
  !requiresHole || openNow || sealedBySediment
def inferDefect (widowAnalogous moreGeneral : Bool) := widowAnalogous && moreGeneral

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-bar-tzadok-unspecified» then decide ((context15bp2.drop 2).take 3 = ["אלעזר", "בר", "צדוק"]) else
  if p = «rabbi-yochanan-hachorani» then decide ((context15bp2.drop 10).take 2 = ["יוחנן", "החורני"]) else
  if p = «shammai» then decide ((words.drop 39).take 2 = ["שתלמיד", "שמאי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 65).take 1 = ["יהושע"]) else
  if p = «beit-tzevoim» then decide ((context15bp7.drop 10).take 3 = ["משפחת", "בית", "צבועים"]) else
  if p = «beit-kofai» then decide ((context15bp7.drop 15).take 3 = ["ומשפחת", "בית", "קופאי"]) else
  false

theorem sediment (sealedJar : Bool) :
    (inPassage «rabbi-elazar-bar-tzadok-unspecified» = true ∧
     inPassage «rabbi-yochanan-hachorani» = true ∧
     (words.drop 9).take 6 = ["חבית", "נקובה", "היתה", "אלא", "שסתמוה", "שמרים"] ∧
     (words.drop 31).take 7 = ["ומודים", "שאם", "ניקבה", "וסתמוה", "שמרים", "שהיא", "טהורה"]) ∧
    (acceptable true false sealedJar = true ↔ sealedJar = true) := by
  refine ⟨by decide, ?_⟩
  cases sealedJar <;> decide

theorem pupilOfShammai (pierced : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «rabbi-yochanan-hachorani» = true ∧
     (words.drop 38).take 4 = ["ואע\"פ", "שתלמיד", "שמאי", "היה"]) ∧
    (acceptable false pierced false ≠ acceptable true pierced false ↔ pierced = false) := by
  refine ⟨by decide, ?_⟩
  cases pierced <;> decide

theorem differentQuestionsOfStatus (capital defect : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 73).take 8 = ["נהי", "נמי", "דממזר", "לא", "הוי", "פגום", "מיהו", "הוי"] ∧
     (words.drop 83).take 8 = ["מה", "אלמנה", "שאין", "איסורה", "נוהג", "בכל", "בנה", "פגום"]) ∧
    ((capital || defect) ≠ capital ↔ capital = false ∧ defect = true) := by
  refine ⟨by decide, ?_⟩
  cases capital <;> cases defect <;> decide

theorem whatTheTestimonyAnswers (a b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «beit-tzevoim» = true ∧
     inPassage «beit-kofai» = true ∧
     (context15bp7.drop 23).take 7 = ["ומהם", "כהנים", "גדולים", "ושמשו", "על", "גבי", "המזבח"] ∧
     (words.drop 103).take 4 = ["תרתי", "קא", "בעי", "מיניה"] ∧
     (words.drop 124).take 6 = ["למיפשט", "ולד", "מחזיר", "גרושתו", "לבית", "הלל"]) ∧
    ((!(a || b)) = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem limitOfTheWidowComparison (distinction : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context16ap1.drop 0).take 5 = ["בני", "צרות", "אני", "מעיד", "לכם"] ∧
     (words.drop 144).take 4 = ["זו", "שאיסורה", "שוה", "בכל"] ∧
     (words.drop 156).take 5 = ["מה", "לאלמנה", "שהיא", "עצמה", "מתחללת"]) ∧
    (inferDefect (!distinction) true = false ↔ distinction = true) := by
  refine ⟨by decide, ?_⟩
  cases distinction <;> decide

end Talmud.TheOliveJarAndTwoFamilies
