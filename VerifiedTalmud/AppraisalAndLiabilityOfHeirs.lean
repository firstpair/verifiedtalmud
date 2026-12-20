import VerifiedTalmud.Catalog
/-! 20a:3–6, 20a:7–8, 20a:9, 20a:10–12, 20a:13–15, 20a:24–26, 20a:31–32. Rava’s question separates an actual unsolicited appraisal from no appraisal at all. Both alternatives reject the latter. They differ on whether an actual estimate needs intent. The fixed amount survives the vower in the stipulated case. A vital part carries the whole amount. The hand carries no fixed amount. Rav Giddel reports a separate assessment reading in Rav’s name for Rabbi Meir. Use doubled units for fractions. The mishnah distinguishes half a valuation from valuation of half a person. Rav Pappa explains Rabbi Yose son of Rabbi Yehuda’s different treatment of the first formula as a safeguard. No such general inference follows. Assessment can apply even to animals, yet an unassessed person’s death prevents this collection. Assume here that the vow already came to judgment. With judgment assumed in both cases and no live subject to appraise, a fixed valuation needs nothing further. The argument does not settle ordinary oral debt. The argument includes a vital portion from the knee upward. For a positive assessment in doubled units the whole exceeds half by exactly the half-share. Judgment has already attached the estate. The later appraisal can disclose the amount where its subject is alive. This is the distinction explained on 20b. -/
namespace Talmud.AppraisalAndLiabilityOfHeirs
open Catalog

set_option maxRecDepth 4096

def paragraph3 : List String := ["אם", "תימצי", "לומר", "כיון", "דקאמר", "שני", "כזה", "אחר", "זה", "דמי", "אמדוהו", "מאליו", "מהו", "מי", "אמרינן", "הא", "אמיד", "מאליו", "וקאי", "או", "דלמא", "בעינן", "כוונה", "לאומדנא"]
def paragraph4 : List String := ["פשוט", "מהא", "חדא", "דתנן", "דמי", "עלי", "ומת", "לא", "יתנו", "יורשין", "שאין", "דמים", "למתים"]
def paragraph5 : List String := ["ואי", "ס\"ד", "אמדוהו", "מאליו", "הוי", "אומדנא", "הא", "אמיד", "וקאי", "מי", "איכא", "גברא", "דלא", "שוי", "ארבעה", "זוזי"]
def paragraph6 : List String := ["אמדוהו", "מאליו", "נחית", "לאומדנא", "דמי", "עלי", "לא", "נחית", "לאומדנא:"]
def paragraph7 : List String := ["מתני׳", "חומר", "בערכין", "מבנדרים", "כיצד", "האומר", "ערכי", "עלי", "ומת", "יתנו", "היורשים", "דמי", "עלי", "ומת", "לא", "יתנו", "היורשים", "שאין", "דמים", "למתים"]
def paragraph8 : List String := ["ערך", "ידי", "וערך", "רגלי", "עלי", "לא", "אמר", "כלום", "ערך", "ראשי", "וערך", "כבידי", "עלי", "נותן", "ערך", "כולו", "זה", "הכלל", "דבר", "שהנשמה", "תלויה", "בו", "נותן", "ערך", "כולו"]
def paragraph9 : List String := ["חצי", "ערכי", "עלי", "נותן", "חצי", "ערכו", "ערך", "חציי", "עלי", "נותן", "ערך", "כולו", "חצי", "דמי", "עלי", "נותן", "חצי", "דמיו", "דמי", "חציי", "עלי", "נותן", "דמי", "כולו", "זה", "הכלל", "דבר", "שהנשמה", "תלויה", "בו", "נותן", "דמי", "כולו"]
def paragraph10 : List String := ["האומר", "ערכו", "של", "פלוני", "עלי", "מת", "הנודר", "והנידר", "יתנו", "היורשין", "דמיו", "של", "פלוני", "עלי", "ומת", "הנודר", "יתנו", "היורשין", "מת", "הנידר", "לא", "יתנו", "היורשין", "שאין", "דמים", "למתים:"]
def paragraph11 : List String := ["גמ׳", "ת\"ר", "חומר", "בנדרים", "מבערכין", "שהנדרים", "חלין", "על", "בהמה", "חיה", "ועוף", "ואין", "נדונים", "בהשג", "יד", "משא\"כ", "בערכין"]
def paragraph12 : List String := ["חומר", "בערכין", "מבנדרים", "כיצד", "אמר", "ערכי", "עלי", "ומת", "יתנו", "יורשין", "דמי", "עלי", "ומת", "לא", "יתנו", "יורשין", "שאין", "דמים", "למתים"]
def paragraph13 : List String := ["אמר", "ערכי", "עלי", "ומת", "יתנו", "יורשין", "ש\"מ", "מלוה", "על", "פה", "גובה", "מן", "היורשין", "שאני", "הכא", "דמלוה", "כתובה", "בתורה", "היא"]
def paragraph14 : List String := ["ש\"מ", "מלוה", "הכתובה", "בתורה", "ככתובה", "בשטר", "דמיא", "הב\"ע", "כשעמד", "בדין"]
def paragraph15 : List String := ["דכוותה", "גבי", "דמי", "עלי", "שעמד", "בדין", "אמאי", "לא", "יתנו", "יורשין", "דמי", "עלי", "מחוסר", "אומדנא", "ערכי", "עלי", "לא", "מחוסר", "ולא", "כלום:"]
def paragraph24 : List String := ["חצי", "דמי", "עלי", "נותן", "כו'", "דמי", "חציי", "עלי", "נותן", "דמי", "כולו:", "מ\"ט"]
def paragraph25 : List String := ["(ויקרא", "כז,", "ב)", "נדר", "בערכך", "נפשות", "כתיב:"]
def paragraph26 : List String := ["זה", "הכלל", "דבר", "שהנשמה", "תלויה", "בו:", "לאתויי", "מן", "הארכובה", "ולמעלה"]
def paragraph31 : List String := ["האומר", "ערכו", "של", "פלוני", "עלי", "ומת", "הנודר", "כו':", "מאי", "ניהו", "שעמד", "בדין"]
def paragraph32 : List String := ["היינו", "הך", "סיפא", "איצטריך", "ליה", "דמיו", "של", "פלוני", "עליו", "ומת", "הנודר", "יתנו", "היורשים"]
def context19bp17 : List String := ["בעי", "רבא", "אמדוהו", "אומד", "של", "נזקין", "ואמר", "דמי", "עלי", "מהו", "מי", "אמר", "הא", "אמדוהו", "חדא", "זימנא", "או", "דילמא", "שאני", "אומדנא", "דבי", "עשרה", "מאומדנא", "דבי", "תלתא"]
def context20ap16 : List String := ["ערך", "ידי", "ורגלי", "עלי", "וכו':", "א\"ר", "גידל", "אמר", "רב", "ונותן", "דמיה"]
def context20ap17 : List String := ["והא", "לא", "אמר", "כלום", "קתני", "לא", "אמר", "כלום", "לרבנן", "ונותן", "דמיה", "לר\"מ"]
def context20ap22 : List String := ["חצי", "ערכי", "עלי", "נותן", "כו':", "ת\"ר", "חצי", "ערכי", "עלי", "נותן", "חצי", "ערכו", "ר'", "יוסי", "בר'", "יהודה", "אומר", "לוקה", "ונותן", "ערך", "שלם"]
def context20ap23 : List String := ["לוקה", "אמאי", "א\"ר", "פפא", "לוקה", "בערך", "שלם", "מ\"ט", "גזירה", "חצי", "ערכי", "אטו", "ערך", "חציו", "וערך", "חציו", "הוי", "דבר", "שהנשמה", "תלויה", "בו:"]
def context20bp1 : List String := ["מהו", "דתימא", "כיון", "דלא", "אמדוהו", "לא", "אישתעבוד", "נכסי", "קמ\"ל", "כיון", "דעמד", "בדין", "אישתעבודי", "אישתעבוד", "נכסי", "ואומדנא", "גלויי", "מילתא", "בעלמא", "הוא:"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph31 ++ paragraph32

def counted (requireIntent estimate intent : Bool) := estimate && (!requireIntent || intent)
def fixedPart (vital : Bool) (amount : Nat) := if vital then amount else 0
def doubled (halfPrice : Bool) (value : Nat) := if halfPrice then value else 2 * value
def collect (judgment fixed alive estimated : Bool) := judgment && (fixed || alive || estimated)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context19bp17.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rav-giddel» then decide ((context20ap16.drop 6).take 1 = ["גידל"]) else
  if p = «rav» then decide ((context20ap16.drop 7).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-meir» then decide ((context20ap17.drop 11).take 1 = ["לר\"מ"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((context20ap22.drop 13).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rav-pappa» then decide ((context20ap23.drop 3).take 1 = ["פפא"]) else
  false

theorem unsolicited (strict : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 3 = ["אמדוהו", "מאליו", "מהו"] ∧
     (words.drop 34).take 3 = ["שאין", "דמים", "למתים"] ∧
     (words.drop 46).take 7 = ["מי", "איכא", "גברא", "דלא", "שוי", "ארבעה", "זוזי"] ∧
     (words.drop 55).take 2 = ["נחית", "לאומדנא"]) ∧
    (counted strict false false = false ∧ counted strict true false = !strict) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

theorem fixedParts (n : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 68).take 5 = ["ערכי", "עלי", "ומת", "יתנו", "היורשים"] ∧
     (words.drop 82).take 8 = ["ערך", "ידי", "וערך", "רגלי", "עלי", "לא", "אמר", "כלום"] ∧
     (words.drop 100).take 7 = ["דבר", "שהנשמה", "תלויה", "בו", "נותן", "ערך", "כולו"]) ∧
    (fixedPart false n = 0 ∧ fixedPart true n = n) := by
  refine ⟨by decide, ?_⟩
  simp [fixedPart]

theorem halves (v : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 107).take 6 = ["חצי", "ערכי", "עלי", "נותן", "חצי", "ערכו"] ∧
     (words.drop 113).take 6 = ["ערך", "חציי", "עלי", "נותן", "ערך", "כולו"]) ∧
    (doubled false v = 2 * doubled true v ∧ (doubled false v = doubled true v ↔ v = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold doubled
  simp <;> omega

theorem contrast (fixed : Bool) :
    ((words.drop 158).take 5 = ["מת", "הנידר", "לא", "יתנו", "היורשין"] ∧
     (words.drop 171).take 6 = ["שהנדרים", "חלין", "על", "בהמה", "חיה", "ועוף"] ∧
     (words.drop 193).take 6 = ["דמי", "עלי", "ומת", "לא", "יתנו", "יורשין"]) ∧
    (collect true fixed false false = fixed) := by
  refine ⟨by decide, ?_⟩
  cases fixed <;> decide

theorem judgment (est : Bool) :
    ((words.drop 208).take 7 = ["ש\"מ", "מלוה", "על", "פה", "גובה", "מן", "היורשין"] ∧
     (words.drop 229).take 2 = ["כשעמד", "בדין"] ∧
     (words.drop 241).take 8 = ["דמי", "עלי", "מחוסר", "אומדנא", "ערכי", "עלי", "לא", "מחוסר"]) ∧
    (collect true true false est = true ∧ collect true false false est = est) := by
  refine ⟨by decide, ?_⟩
  cases est <;> decide

theorem assessmentHalf (v : Nat) :
    ((words.drop 256).take 6 = ["דמי", "חציי", "עלי", "נותן", "דמי", "כולו:"] ∧
     (words.drop 266).take 4 = ["נדר", "בערכך", "נפשות", "כתיב:"] ∧
     (words.drop 277).take 3 = ["מן", "הארכובה", "ולמעלה"]) ∧
    (0 < v → doubled true v < doubled false v ∧ doubled false v - doubled true v = v) := by
  refine ⟨by decide, ?_⟩
  simp [doubled] <;> omega

theorem lien (prior : Bool) :
    ((context20bp1.drop 9).take 6 = ["כיון", "דעמד", "בדין", "אישתעבודי", "אישתעבוד", "נכסי"] ∧
     (words.drop 288).take 4 = ["מאי", "ניהו", "שעמד", "בדין"] ∧
     (words.drop 297).take 8 = ["דמיו", "של", "פלוני", "עליו", "ומת", "הנודר", "יתנו", "היורשים"]) ∧
    (collect true false true prior = true ∧ collect true false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

end Talmud.AppraisalAndLiabilityOfHeirs
