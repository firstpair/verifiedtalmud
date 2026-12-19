import VerifiedTalmud.Catalog
/-! 35b:1–3, 35b:6–7, 35b:8–9, 35b:10–12, 35b:18, 35b:23, 35b:25–26. The objection invokes the special effect on bedding and seats. The answer distinguishes initial inclusion from separation on the second sighting. Hold the days fixed as in the question. In the postpartum purity period immersion changes the result, whereas a renewed menstrual sighting is impure even after immersion. After the count but without immersion, the continued effect even when dry is precisely what the two schools dispute. For a birth with ziva before immersion, completion of the count distinguishes the baraita’s dispute from agreement in the mishnah. Compare Beit Shammai’s fluid analogy with Beit Hillel’s treatment as blood. This is the objection posed to the two accounts of the source. The challenge presupposes an interruption. Under the two-source view of Levi a new flow could then have a different source, unlike Rav’s single-source account. In the proposed answer for Levi, the days alone suffice for the comparison with an ordinary birth. In the ziva case a count is still needed. Test that distinction only. -/
namespace Talmud.CountingBeforeImmersion
open Catalog

def paragraph1 : List String := ["שהוא", "עושה", "משכב", "ומושב"]
def paragraph2 : List String := ["אימת", "אילימא", "בראייה", "שניה", "היכא", "הוה", "בכלל", "בעל", "קרי", "אלא", "פשיטא", "בראייה", "ראשונה", "וקתני", "להקל", "עליו", "שאינו", "מטמא", "באונס"]
def paragraph3 : List String := ["ותסברא", "להחמיר", "עליו", "שהוא", "עושה", "משכב", "ומושב", "בראייה", "ראשונה", "בר", "משכב", "ומושב", "הוא"]
def paragraph6 : List String := ["דם", "היולדת", "שלא", "טבלה", "וכו'"]
def paragraph7 : List String := ["תניא", "אמרו", "להן", "בית", "הלל", "לבית", "שמאי", "אי", "אתם", "מודים", "בנדה", "שלא", "טבלה", "וראתה", "דם", "שהיא", "טמאה", "אמרו", "להם", "בית", "שמאי", "לא", "אם", "אמרתם", "בנדה", "שאפילו", "טבלה", "וראתה", "טמאה", "תאמרו", "ביולדת", "שאם", "טבלה", "וראתה", "שהיא", "טהורה"]
def paragraph8 : List String := ["אמרו", "להם", "יולדת", "בזוב", "תוכיח", "שאם", "טבלה", "וראתה", "לאחר", "ימי", "ספירה", "טהורה", "לא", "טבלה", "וראתה", "טמאה"]
def paragraph9 : List String := ["אמרו", "להם", "הוא", "הדין", "והיא", "התשובה"]
def paragraph10 : List String := ["למימרא", "דפליגי", "והתנן", "ומודים", "ביולדת", "בזוב", "שהיא", "מטמאה", "לח", "ויבש"]
def paragraph11 : List String := ["לא", "קשיא", "כאן", "שספרה", "כאן", "שלא", "ספרה"]
def paragraph12 : List String := ["והתניא", "יולדת", "בזוב", "שספרה", "ולא", "טבלה", "וראתה", "הלכו", "בית", "שמאי", "לשיטתן", "וב\"ה", "לשיטתן"]
def paragraph18 : List String := ["מיתיבי", "דם", "היולדת", "שלא", "טבלה", "בית", "שמאי", "אומרים", "כרוקה", "וכמימי", "רגליה", "וב\"ה", "אומרים", "מטמא", "לח", "ויבש"]
def paragraph23 : List String := ["ת\"ש", "ומודים", "ביולדת", "בזוב", "שהיא", "מטמאה", "לח", "ויבש", "ס\"ד", "הכא", "נמי", "דפסקה"]
def paragraph25 : List String := ["אמר", "לך", "הכא", "נמי", "בשופעת", "אי", "בשופעת", "למאי", "איצטריך"]
def paragraph26 : List String := ["לב\"ש", "איצטריך", "אף", "על", "גב", "דקאמרי", "בית", "שמאי", "מעין", "אחד", "הוא", "וביומי", "תלה", "רחמנא", "הני", "מילי", "ביולדת", "גרידתא", "דשלימו", "להו", "יומי", "אבל", "יולדת", "בזוב", "דבעי", "ספירה", "לא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph18 ++ paragraph23 ++ paragraph25 ++ paragraph26
def context35ap14 : List String := ["תא", "שמע", "רבי", "יצחק", "אומר", "והלא", "זב", "בכלל", "בעל", "קרי", "היה", "ולמה", "יצא", "להקל", "עליו", "ולהחמיר", "עליו", "להקל", "עליו", "שאין", "מטמא", "באונס", "ולהחמיר", "עליו"]
def context35bp13 : List String := ["איתמר", "רב", "אמר", "מעין", "אחד", "הוא", "התורה", "טמאתו", "והתורה", "טהרתו"]
def context35bp14 : List String := ["ולוי", "אמר", "שני", "מעינות", "הם", "נסתם", "הטמא", "נפתח", "הטהור", "נסתם", "הטהור", "נפתח", "הטמא"]
def context35bp4 : List String := ["אלא", "הכי", "קאמר", "רבי", "יצחק", "אומר", "והלא", "זב", "בכלל", "בעל", "קרי", "היה", "בראייה", "ראשונה", "ולמה", "יצא", "בראייה", "שנייה", "להקל", "עליו", "ולהחמיר", "עליו", "להקל", "עליו", "שאינו", "מטמא", "באונס", "ולהחמיר", "עליו", "שהוא", "עושה", "משכב", "ומושב"]
def bedding (second : Bool) := second
def appliesDry (counted hillel : Bool) := !counted || hillel
def ordinary (moist hillel : Bool) := moist || hillel
def challenge (ceased twoSources : Bool) := ceased && twoSources
def fulfilled (days counted dischargeCase : Bool) := days && (!dischargeCase || counted)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context35ap14.drop 2).take 3 = ["רבי", "יצחק", "אומר"]) else
  if p = «rav» then decide ((context35bp13.drop 1).take 5 = ["רב", "אמר", "מעין", "אחד", "הוא"]) else
  if p = «levi-b-sisi» then decide ((context35bp14.drop 0).take 5 = ["ולוי", "אמר", "שני", "מעינות", "הם"]) else
  false

theorem whichSighting  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 4 = ["שהוא", "עושה", "משכב", "ומושב"] ∧
     (words.drop 13).take 4 = ["אלא", "פשיטא", "בראייה", "ראשונה"] ∧
     (words.drop 30).take 6 = ["בראייה", "ראשונה", "בר", "משכב", "ומושב", "הוא"]) ∧
    (((context35bp4.drop 12).take 6 = ["בראייה", "ראשונה", "ולמה", "יצא", "בראייה", "שנייה"]) ∧ (bedding false = false ∧ bedding true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem comparison (postpartum : Bool) :
    ((words.drop 36).take 4 = ["דם", "היולדת", "שלא", "טבלה"] ∧
     (words.drop 66).take 4 = ["שאפילו", "טבלה", "וראתה", "טמאה"] ∧
     (words.drop 72).take 5 = ["שאם", "טבלה", "וראתה", "שהיא", "טהורה"]) ∧
    ((if postpartum then false else true) = true ↔ postpartum = false) := by
  refine ⟨by decide, ?_⟩
  cases postpartum <;> decide

theorem disputedPremise  :
    ((words.drop 89).take 4 = ["לא", "טבלה", "וראתה", "טמאה"] ∧
     (words.drop 95).take 4 = ["הוא", "הדין", "והיא", "התשובה"]) ∧
    (appliesDry true true ≠ appliesDry true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem count (counted : Bool) :
    ((words.drop 102).take 7 = ["ומודים", "ביולדת", "בזוב", "שהיא", "מטמאה", "לח", "ויבש"] ∧
     (words.drop 111).take 5 = ["כאן", "שספרה", "כאן", "שלא", "ספרה"] ∧
     (words.drop 119).take 3 = ["שספרה", "ולא", "טבלה"]) ∧
    (appliesDry counted false ≠ appliesDry counted true ↔ counted = true) := by
  refine ⟨by decide, ?_⟩
  cases counted <;> decide

theorem moisture (moist : Bool) :
    ((words.drop 134).take 6 = ["בית", "שמאי", "אומרים", "כרוקה", "וכמימי", "רגליה"] ∧
     (words.drop 140).take 5 = ["וב\"ה", "אומרים", "מטמא", "לח", "ויבש"]) ∧
    (ordinary moist false = moist ∧ ordinary moist true = true) := by
  refine ⟨by decide, ?_⟩
  cases moist <;> decide

theorem suggestion (two : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 153).take 4 = ["ס\"ד", "הכא", "נמי", "דפסקה"]) ∧
    (challenge true two = two ∧ challenge false two = false) := by
  refine ⟨by decide, ?_⟩
  cases two <;> decide

theorem continuous (counted : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 159).take 3 = ["הכא", "נמי", "בשופעת"] ∧
     (words.drop 187).take 6 = ["אבל", "יולדת", "בזוב", "דבעי", "ספירה", "לא"]) ∧
    (fulfilled true counted false = true ∧ fulfilled true counted true = counted) := by
  refine ⟨by decide, ?_⟩
  cases counted <;> decide

end Talmud.CountingBeforeImmersion
