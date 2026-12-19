import VerifiedTalmud.Catalog
/-! 20a:1, 20a:2–3, 20a:5–6, 20a:7–8, 20a:9–10, 20a:11, 20a:12, 20a:13–14. For the alternatives posed here exposure of the outer surface alone spares earthenware. Facing inward or substituting metal removes that argument. In contrast to the excluded list, the grass must be of no use as fodder. Rabbah and Rav Pappa separately explain why spontaneous growth need not be removed for the sake of the wall. Keep the units attached to each figure. Thick cloth like sacking need not be actual sacking, so the three-fingerbreadth side still applies. Treat the objection about detaching flesh as answered by animal suffering. Tethering still leaves the separate objections of slaughter or sale whenever either is viable. For the tethered bird unsuitable for food or sale, the remaining suggested use is as a child’s plaything. A similar-looking bird that scratches answers this objection. The initial restraint does not answer release by another. Model custody only as ruling out the proposed intervention. Record the two distinct actions in the historical baraita, lifting and feeding in place. These are textual categories only. Bitterness and thorns answer culinary use and tanning. A shard protects the wall. The continuation takes the shard to be below the size needed to screen the opening by itself. -/
namespace Talmud.ObjectsRemainingInTheWindow
open Catalog

def paragraph1 : List String := ["היא", "גופה", "תיחוץ", "דהא", "כלי", "חרש", "אינו", "מטמא", "מגבו", "אלא", "דפומא", "לגאו", "ואי", "בעית", "אימא", "לעולם", "דפומא", "לבר", "הכא", "במאי", "עסקינן", "בחבית", "של", "מתכת"]
def paragraph2 : List String := ["מיתיבי", "עשבין", "שתלשן", "והניחן", "בחלון", "או", "שעלו", "מאליהן", "בחלונות", "ומטלוניות", "שאין", "בהן", "שלש", "על", "שלש", "והאבר", "והבשר", "המדולדלין", "בבהמה", "ובחיה", "ועוף", "ששכן", "בחלון", "ועובד", "כוכבים", "שישב", "בחלון", "ובן", "שמנה", "המונח", "בחלון", "והמלח", "וכלי", "חרס", "וספר", "תורה", "כולם", "ממעטין", "בחלון", "אבל", "השלג", "והברד", "והגליד", "והכפור", "והמים", "כולן", "אין", "ממעטין", "בחלון"]
def paragraph3 : List String := ["והא", "עשבין", "חזו", "לבהמתו", "באפרזתא"]
def paragraph5 : List String := ["מטלוניות", "חזו", "ליה", "לקריעה", "דלבושא", "בסמיכתא", "חזו", "לאומנא", "בריסקא"]
def paragraph6 : List String := ["אי", "בריסקא", "שאין", "בהן", "שלש", "על", "שלש", "שאין", "בהן", "ארבעה", "על", "ארבעה", "מיבעי", "ליה", "כעין", "ריסקא"]
def paragraph7 : List String := ["והאבר", "והבשר", "המדולדלין", "בבהמה", "ובחיה", "ערקא", "ואזלא", "בקשורה"]
def paragraph8 : List String := ["שחיט", "לה", "בטמאה", "מזבין", "לה", "לנכרי", "בכחושה", "פסיק", "שדי", "לה", "לכלבים", "כיון", "דאיכא", "צער", "בעלי", "חיים", "לא", "עביד"]
def paragraph9 : List String := ["ועוף", "ששכן", "בחלון", "פרח", "ואזיל", "בקשור", "שחיט", "ליה", "בטמא", "מזבין", "ליה", "לנכרי", "בקלניתא"]
def paragraph10 : List String := ["יהיב", "ליה", "לינוקא", "במסרט", "קלניתא", "לא", "מסרטא", "כעין", "קלניתא"]
def paragraph11 : List String := ["ועובד", "כוכבים", "שישב", "בחלון", "קאי", "ואזיל", "בכפות", "אתי", "חבריה", "שרי", "ליה", "במצורע", "אתי", "מצורע", "חבריה", "שרי", "ליה", "אלא", "בחבושי", "מלכות"]
def paragraph12 : List String := ["ובן", "שמנה", "המונח", "בחלון", "אתיא", "אמיה", "דריא", "ליה", "בשבת", "דתניא", "בן", "שמנה", "הרי", "הוא", "כאבן", "ואסור", "לטלטלו", "בשבת", "אבל", "אמו", "שוחה", "עליו", "ומניקתו", "מפני", "הסכנה"]
def paragraph13 : List String := ["מלח", "חזיא", "ליה", "במרירתא", "חזיא", "לעורות", "דאית", "בה", "קוצי"]
def paragraph14 : List String := ["כיון", "דקשיא", "לכותל", "שקלא", "דיתבא", "אחספא", "חספא", "גופא", "תיחוץ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context20ap4 : List String := ["או", "שעלו", "מאליהן", "כיון", "דקשו", "לכותל", "שקיל", "להו", "אמר", "רבה", "בכותל", "חורבה", "רב", "פפא", "אמר", "אפילו", "בכותל", "יישוב", "בבאין", "חוץ", "לשלשה", "לחלון"]
def context19bp13 : List String := ["האי", "חבית", "היכי", "דמיא", "אי", "דפומא", "לבר"]
def context20bp1 : List String := ["דלית", "בה", "שיעורא", "כדתנן", "חרס", "כדי", "ליתן", "בין", "פצים", "לחבירו"]
def barrier (metal inward : Bool) := !(metal || inward)
def remains (canLeave useful : Bool) := !(canLeave || useful)
def stays (tied food saleable : Bool) := remains (!tied) (food || saleable)
def salt (bitter thorns shield : Bool) := bitter && thorns && shield
def cloth (actualSack : Bool) := if actualSack then (4,"handbreadths") else (3,"fingerbreadths")
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context20ap4.drop 8).take 4 = ["אמר", "רבה", "בכותל", "חורבה"]) else
  if p = «rav-pappa» then decide ((context20ap4.drop 12).take 6 = ["רב", "פפא", "אמר", "אפילו", "בכותל", "יישוב"]) else
  false

theorem barrel (metal inward : Bool) :
    ((words.drop 4).take 5 = ["כלי", "חרש", "אינו", "מטמא", "מגבו"] ∧
     (words.drop 9).take 3 = ["אלא", "דפומא", "לגאו"] ∧
     (words.drop 21).take 3 = ["בחבית", "של", "מתכת"]) ∧
    (((context19bp13.drop 0).take 7 = ["האי", "חבית", "היכי", "דמיא", "אי", "דפומא", "לבר"]) ∧ (barrier metal inward = true ↔ metal = false ∧ inward = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases metal <;> cases inward <;> decide

theorem grass (fodder : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 25).take 4 = ["עשבין", "שתלשן", "והניחן", "בחלון"] ∧
     (words.drop 69).take 4 = ["כולן", "אין", "ממעטין", "בחלון"] ∧
     (words.drop 73).take 5 = ["והא", "עשבין", "חזו", "לבהמתו", "באפרזתא"]) ∧
    (remains false fodder = !fodder) := by
  refine ⟨by decide, ?_⟩
  cases fodder <;> decide

theorem textile  :
    ((words.drop 78).take 4 = ["מטלוניות", "חזו", "ליה", "לקריעה"] ∧
     (words.drop 94).take 5 = ["שאין", "בהן", "ארבעה", "על", "ארבעה"] ∧
     (words.drop 101).take 2 = ["כעין", "ריסקא"]) ∧
    (cloth false = (3,"fingerbreadths") ∧ cloth true = (4,"handbreadths")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem attached (edible saleable : Bool) :
    ((words.drop 108).take 3 = ["ערקא", "ואזלא", "בקשורה"] ∧
     (words.drop 113).take 5 = ["בטמאה", "מזבין", "לה", "לנכרי", "בכחושה"] ∧
     (words.drop 122).take 7 = ["כיון", "דאיכא", "צער", "בעלי", "חיים", "לא", "עביד"]) ∧
    (stays true edible saleable = true ↔ edible = false ∧ saleable = false) := by
  refine ⟨by decide, ?_⟩
  cases edible <;> cases saleable <;> decide

theorem bird (scratches : Bool) :
    ((words.drop 132).take 3 = ["פרח", "ואזיל", "בקשור"] ∧
     (words.drop 142).take 4 = ["יהיב", "ליה", "לינוקא", "במסרט"] ∧
     (words.drop 149).take 2 = ["כעין", "קלניתא"]) ∧
    ((stays true false false && scratches) = scratches) := by
  refine ⟨by decide, ?_⟩
  cases scratches <;> decide

theorem custody (released : Bool) :
    ((words.drop 158).take 4 = ["אתי", "חבריה", "שרי", "ליה"] ∧
     (words.drop 168).take 3 = ["אלא", "בחבושי", "מלכות"]) ∧
    (remains released false = !released) := by
  refine ⟨by decide, ?_⟩
  cases released <;> decide

theorem care  :
    ((words.drop 179).take 4 = ["בשבת", "דתניא", "בן", "שמנה"] ∧
     (words.drop 189).take 7 = ["אבל", "אמו", "שוחה", "עליו", "ומניקתו", "מפני", "הסכנה"]) ∧
    ([("lift",false),("feed",true)].map Prod.snd = [false,true]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem saltOnAShard (shield : Bool) :
    ((words.drop 196).take 4 = ["מלח", "חזיא", "ליה", "במרירתא"] ∧
     (words.drop 200).take 5 = ["חזיא", "לעורות", "דאית", "בה", "קוצי"] ∧
     (words.drop 209).take 5 = ["דיתבא", "אחספא", "חספא", "גופא", "תיחוץ"]) ∧
    (((context20bp1.drop 0).take 3 = ["דלית", "בה", "שיעורא"]) ∧ (salt true true shield = shield)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases shield <;> decide

end Talmud.ObjectsRemainingInTheWindow
