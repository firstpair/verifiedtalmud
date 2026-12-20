import VerifiedTalmud.Catalog
/-! 22a:1, 22a:2, 22a:3–4, 22a:5, 22a:6–7, 22a:8, 22a:9. Compare two entrants by their arrival times at the specified threshold on the ramp. The original procedure uses a draw for ties. The replacement always uses it. Check the number displayed and the independent exclusion of a thumb. This models the permitted signals, not how a double display is counted later. After the injury, the decision to draw among candidates is independent of either arrival time. The proof concerns the procedure and makes no prediction of risk. The objection distinguishes acts concluding daytime service from night service with no such link. Hold the physical time fixed at night. Allow earlier washing to serve the later work without classifying removal of ashes itself as daytime service. The broader reading matters when prior preparation suffices by itself. Model the alternative explanation with separate costs for staying up and rising. A volunteer comes when the reward meets the relevant cost. In Rav Ashi’s second ordinance assume the extra services are valued positively. For a fixed draw and threshold, state when the extra value converts insufficient incentive into enough. -/
namespace Talmud.FromTheRampRaceToTwoOrdinances
open Catalog

def paragraph1 : List String := ["מתני׳", "בראשונה", "כל", "מי", "שרוצה", "לתרום", "את", "המזבח", "תורם", "ובזמן", "שהן", "מרובין", "רצין", "ועולין", "בכבש", "כל", "הקודם", "את", "חבירו", "בארבע", "אמות", "זכה", "ואם", "היו", "שניהן", "שוין", "הממונה", "אומר", "להן", "הצביעו"]
def paragraph2 : List String := ["ומה", "הן", "מוציאין", "אחת", "או", "שתים", "ואין", "מוציאין", "אגודל", "במקדש"]
def paragraph3 : List String := ["מעשה", "שהיו", "שניהם", "שוין", "ורצין", "ועולין", "בכבש", "ודחף", "אחד", "מהן", "את", "חבירו", "ונפל", "ונשברה", "רגלו", "וכיון", "שראו", "בית", "דין", "שבאין", "לידי", "סכנה", "התקינו", "שלא", "יהו", "תורמין", "את", "המזבח", "אלא", "בפייס", "ארבע", "פייסות", "היו", "שם", "וזה", "הפייס", "הראשון"]
def paragraph4 : List String := ["גמ׳", "והא", "מעיקרא", "מאי", "טעמא", "לא", "תקינו", "לה", "רבנן", "פייסא", "מעיקרא", "סבור", "כיון", "דעבודת", "לילה", "היא", "לא", "חשיבא", "להו", "ולא", "אתו", "כיון", "דחזו", "דקאתו", "ואתו", "לידי", "סכנה", "תקינו", "לה", "פייסא"]
def paragraph5 : List String := ["והרי", "איברים", "ופדרים", "דעבודת", "לילה", "היא", "ותקינו", "לה", "רבנן", "פייסא", "סוף", "עבודה", "דיממא", "היא"]
def paragraph6 : List String := ["האי", "נמי", "תחלת", "עבודה", "דיממא", "היא", "דאמר", "ר'", "יוחנן", "קידש", "ידיו", "לתרומת", "הדשן", "למחר", "אין", "צריך", "לקדש", "שכבר", "קידש", "מתחילת", "עבודה"]
def paragraph7 : List String := ["אימא", "שכבר", "קידש", "מתחילה", "לעבודה"]
def paragraph8 : List String := ["איכא", "דאמרי", "מעיקרא", "סבור", "כיון", "דאיכא", "אונס", "שינה", "לא", "אתו", "כיון", "דחזו", "דאתו", "וקאתו", "נמי", "לידי", "סכנה", "תקינו", "לה", "רבנן", "פייסא", "והרי", "איברים", "ופדרים", "דאיכא", "אונס", "שינה", "ותקינו", "לה", "רבנן", "פייסא", "שאני", "מיגנא", "ממיקם"]
def paragraph9 : List String := ["ותקנתא", "להך", "גיסא", "הואי", "תקנתא", "להאי", "גיסא", "הואי", "דתניא", "מי", "שזכה", "בתרומת", "הדשן", "(יזכה)", "בסידור", "מערכה", "ובשני", "גזירי", "עצים"]
def context22ap10 : List String := ["אמר", "רב", "אשי", "שתי", "תקנות", "הוו", "מעיקרא", "סבור", "לא", "אתו", "כיון", "דחזו", "דקאתו", "ואתו", "נמי", "לידי", "סכנה", "תקינו", "לה", "פייסא", "כיון", "דתקינו", "לה", "פייסא", "לא", "אתו", "אמרי", "מי", "יימר", "דמתרמי", "לן", "הדר", "תקינו", "להו", "מי", "שזכה", "בתרומת", "הדשן", "יזכה", "בסידור", "מערכה", "ובשני", "גזירי", "עצים", "כי", "היכי", "דניתו", "וניפייסו"]
def context22ap11 : List String := ["ובזמן", "שהן", "מרובין", "וכו'", "אמר", "רב", "פפא", "פשיטא", "לי", "ארבע", "אמות", "דארעא", "לא", "רצין", "ועולין", "בכבש", "תנן", "קמייתא", "נמי", "לא", "רצין", "ועולין", "בכבש", "תנן", "והדר", "כל", "הקודם", "את", "חבירו"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def lottery (enacted : Bool) (first second : Nat) :=
  enacted || decide (first = second)
def accepted (count : Nat) (thumb : Bool) :=
  decide (count = 1 ∨ count = 2) && !thumb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 129).take 3 = ["יוחנן", "קידש", "ידיו"]) else
  if p = «rav-ashi» then decide ((context22ap10.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem theTie (a b : Nat) :
    ((context22ap11.drop 9).take 4 = ["ארבע", "אמות", "דארעא", "לא"] ∧
     (words.drop 22).take 8 = ["ואם", "היו", "שניהן", "שוין", "הממונה", "אומר", "להן", "הצביעו"]) ∧
    (lottery false a b ≠ lottery true a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  simp [lottery]

theorem theCount (n : Nat) (thumb : Bool) :
    ((words.drop 33).take 7 = ["אחת", "או", "שתים", "ואין", "מוציאין", "אגודל", "במקדש"]) ∧
    (accepted n thumb = true ↔ 1 ≤ n ∧ n ≤ 2 ∧ thumb = false) := by
  refine ⟨by decide, ?_⟩
  cases thumb <;> simp [accepted] <;> omega

theorem noRaceAdvantage (a b c d : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 55).take 7 = ["וכיון", "שראו", "בית", "דין", "שבאין", "לידי", "סכנה"] ∧
     (words.drop 102).take 5 = ["לידי", "סכנה", "תקינו", "לה", "פייסא"]) ∧
    (lottery true a b = lottery true c d ∧ lottery true a b = true) := by
  refine ⟨by decide, ?_⟩
  simp [lottery]

theorem finishingDayService (daylight finishesDay : Bool) :
    ((words.drop 117).take 4 = ["סוף", "עבודה", "דיממא", "היא"]) ∧
    ((daylight || finishesDay) ≠ daylight ↔ daylight = false ∧ finishesDay = true) := by
  refine ⟨by decide, ?_⟩
  cases daylight <;> cases finishesDay <;> decide

theorem beforeOrAtTheStart (startsDay prepared : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 138).take 4 = ["שכבר", "קידש", "מתחילת", "עבודה"] ∧
     (words.drop 143).take 4 = ["שכבר", "קידש", "מתחילה", "לעבודה"]) ∧
    ((startsDay || prepared) ≠ startsDay ↔ startsDay = false ∧ prepared = true) := by
  refine ⟨by decide, ?_⟩
  cases startsDay <;> cases prepared <;> decide

theorem twoSleepCosts (stay rise reward : Nat) :
    ((words.drop 178).take 3 = ["שאני", "מיגנא", "ממיקם"]) ∧
    (stay ≤ reward ∧ ¬ rise ≤ reward ↔ stay ≤ reward ∧ reward < rise) := by
  refine ⟨by decide, ?_⟩
  omega

theorem largerPrize (reward required extra : Nat) :
    (inPassage «rav-ashi» = true ∧
     (context22ap10.drop 3).take 3 = ["שתי", "תקנות", "הוו"] ∧
     (words.drop 190).take 10 = ["מי", "שזכה", "בתרומת", "הדשן", "(יזכה)", "בסידור", "מערכה", "ובשני", "גזירי", "עצים"]) ∧
    (reward < required → (required ≤ reward + extra ↔ required - reward ≤ extra)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FromTheRampRaceToTwoOrdinances
