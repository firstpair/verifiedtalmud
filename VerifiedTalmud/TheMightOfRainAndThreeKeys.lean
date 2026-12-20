import VerifiedTalmud.Catalog
/-! 2a:6–7, 2a:8–10, 2a:11, 2a:12–13. A prior mention in the blessings can ground the wording. Model the objection as also requiring a link to the immediately preceding judgment concerning water to explain placement. Use Rabba bar Sheila’s link through the repeated term for searching. Job supplies rain, Isaiah applies the term to creation, and the verse about mountains adds might. Each premise matters to this argument. Model this textual inference alone. Identifying the service gives the prayer setting. The adjacent promise associates rain with that setting. Check the openings associated with rain, Rachel giving birth, and Ezekiel’s graves. In the reply for Rabbi Yoḥanan livelihood is subsumed under rain. Exactly that fourth description changes under the identification. -/
namespace Talmud.TheMightOfRainAndThreeKeys
open Catalog

def paragraph6 : List String := ["וליתני", "התם", "מ\"ש", "דשבקיה", "עד", "הכא"]
def paragraph7 : List String := ["אלא", "תנא", "מראש", "השנה", "סליק", "דתנן", "ובחג", "נידונין", "על", "המים", "ואיידי", "דתנא", "ובחג", "נידונין", "על", "המים", "תנא", "מאימתי", "מזכירין", "גבורות", "גשמים"]
def paragraph8 : List String := ["וליתני", "מאימתי", "מזכירין", "על", "הגשמים", "מאי", "גבורות", "גשמים", "א\"ר", "יוחנן", "מפני", "שיורדין", "בגבורה", "שנאמר", "(איוב", "ה,", "ט)", "עושה", "גדולות", "עד", "אין", "חקר", "ונפלאות", "עד", "אין", "מספר", "וכתיב", "(איוב", "ה,", "י)", "הנותן", "מטר", "על", "פני", "ארץ", "ושולח", "מים", "על", "פני", "חוצות"]
def paragraph9 : List String := ["מאי", "משמע", "אמר", "רבה", "בר", "שילא", "אתיא", "חקר", "חקר", "מברייתו", "של", "עולם"]
def paragraph10 : List String := ["כתיב", "הכא", "עושה", "גדולות", "עד", "אין", "חקר", "וכתיב", "התם", "(ישעיהו", "מ,", "כח)", "הלא", "ידעת", "אם", "לא", "שמעת", "אלהי", "עולם", "ה'", "בורא", "קצות", "הארץ", "לא", "ייעף", "ולא", "ייגע", "אין", "חקר", "לתבונתו", "וכתיב", "(תהלים", "סה,", "ז)", "מכין", "הרים", "בכחו", "נאזר", "בגבורה"]
def paragraph11 : List String := ["ומנא", "לן", "דבתפלה", "דתניא", "(דברים", "יא,", "יג)", "לאהבה", "את", "ה'", "אלהיכם", "ולעבדו", "בכל", "לבבכם", "איזו", "היא", "עבודה", "שהיא", "בלב", "הוי", "אומר", "זו", "תפלה", "וכתיב", "בתריה", "(דברים", "יא,", "יד)", "ונתתי", "מטר", "ארצכם", "בעתו", "יורה", "ומלקוש"]
def paragraph12 : List String := ["אמר", "ר'", "יוחנן", "ג'", "מפתחות", "בידו", "של", "הקב\"ה", "שלא", "נמסרו", "ביד", "שליח", "ואלו", "הן", "מפתח", "של", "גשמים", "מפתח", "של", "חיה", "מפתח", "של", "תחיית", "המתים"]
def paragraph13 : List String := ["מפתח", "של", "גשמים", "דכתיב", "(דברים", "כח,", "יב)", "יפתח", "ה'", "לך", "את", "אוצרו", "הטוב", "את", "השמים", "לתת", "מטר", "ארצך", "בעתו", "מפתח", "של", "חיה", "מנין", "דכתיב", "ויזכור", "אלהים", "את", "רחל", "וישמע"]
def context2bp1 : List String := ["אליה", "אלהים", "ויפתח", "את", "רחמה", "מפתח", "של", "תחיית", "המתים", "מנין", "דכתיב", "(יחזקאל", "לז,", "יג)", "וידעתם", "כי", "אני", "ה'", "בפתחי", "את", "קברותיכם"]
def context2bp2 : List String := ["במערבא", "אמרי", "אף", "מפתח", "של", "פרנסה", "דכתיב", "(תהלים", "קמה,", "טז)", "פותח", "את", "ידך", "וגו'", "ור'", "יוחנן", "מאי", "טעמא", "לא", "קא", "חשיב", "להא", "אמר", "לך", "גשמים", "היינו", "פרנסה:"]
def context2ap5 : List String := ["דקתני", "מזכירין", "גבורות", "גשמים", "בתחיית", "המתים", "ושואלין", "בברכת", "השנים", "והבדלה", "בחונן", "הדעת", "וקתני", "מאימתי", "מזכירין", "גבורות", "גשמים"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

inductive Key where
  | rain | birth | revival | livelihood
  deriving DecidableEq
def refer : Key → Key
  | .livelihood => .rain
  | k => k
def listKeys := [Key.rain, .birth, .revival]
def bridge (rainVerse creationVerse strength : Bool) :=
  rainVerse && creationVerse && strength

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «book-of-job» then decide ((words.drop 41).take 3 = ["(איוב", "ה,", "ט)"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 69).take 4 = ["אמר", "רבה", "בר", "שילא"]) else
  if p = «isaiah» then decide ((words.drop 88).take 3 = ["(ישעיהו", "מ,", "כח)"]) else
  if p = «rachel» then decide ((words.drop 200).take 4 = ["ויזכור", "אלהים", "את", "רחל"]) else
  if p = «ezekiel» then decide ((context2bp1.drop 11).take 3 = ["(יחזקאל", "לז,", "יג)"]) else
  false

theorem whichPredecessor (already water : Bool) :
    ((context2ap5.drop 1).take 5 = ["מזכירין", "גבורות", "גשמים", "בתחיית", "המתים"] ∧
     (words.drop 2).take 4 = ["מ\"ש", "דשבקיה", "עד", "הכא"] ∧
     (words.drop 12).take 4 = ["ובחג", "נידונין", "על", "המים"]) ∧
    ((already && !water) = true ↔ already = true ∧ (already && water) = false) := by
  refine ⟨by decide, ?_⟩
  cases already <;> cases water <;> decide

theorem mightThroughCreation (j i s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «book-of-job» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 37).take 3 = ["מפני", "שיורדין", "בגבורה"] ∧
     (words.drop 73).take 6 = ["אתיא", "חקר", "חקר", "מברייתו", "של", "עולם"] ∧
     (words.drop 106).take 3 = ["אין", "חקר", "לתבונתו"]) ∧
    (bridge j i s = false ↔ j = false ∨ i = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases i <;> cases s <;> decide

theorem prayerSetting (prayer adjacent : Bool) :
    ((words.drop 132).take 9 = ["איזו", "היא", "עבודה", "שהיא", "בלב", "הוי", "אומר", "זו", "תפלה"]) ∧
    ((prayer && adjacent) ≠ prayer ↔ prayer = true ∧ adjacent = false) := by
  refine ⟨by decide, ?_⟩
  cases prayer <;> cases adjacent <;> decide

theorem howManyKeys (k : Key) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rachel» = true ∧
     inPassage «ezekiel» = true ∧
     (context2bp1.drop 0).take 5 = ["אליה", "אלהים", "ויפתח", "את", "רחמה"] ∧
     (context2bp2.drop 24).take 3 = ["גשמים", "היינו", "פרנסה:"] ∧
     (words.drop 166).take 10 = ["מפתח", "של", "גשמים", "מפתח", "של", "חיה", "מפתח", "של", "תחיית", "המתים"] ∧
     (words.drop 183).take 6 = ["יפתח", "ה'", "לך", "את", "אוצרו", "הטוב"]) ∧
    (listKeys.contains (refer k) = true ∧ (refer k ≠ k ↔ k = .livelihood) ∧ listKeys.length = 3) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheMightOfRainAndThreeKeys
