import VerifiedTalmud.Catalog
/-! 70a:1–2, 70a:3–4, 70a:6–7, 70a:15–17, 70a:18–20, 70a:21–22. Test the proposed extension of Rabbi Yehuda’s earlier exclusion. Use a separate relevant carcass prohibition only for an otherwise permitted species, holding the fact of death fixed. Compare their ordinary food statuses before death. Both permit both parts or prohibit both parts. Only the domesticated kosher case distinguishes them, so the distinction alone cannot separate the first two cases. Following Abaye’s proposed comparison, test earlier fitness of the individual or the possibility of fitness in its species. The species distinction still applies to the bird that was never individually fit. In the account of Rabbi Meir, one measure fixes an olive-bulk and the other the time allowed to consume it. Even at the exact minimum, moving one time unit beyond the window changes the result. The first suggested analogy takes purification through slaughter as its guide. Of the two domestic species classes it selects the kosher one. The second route gives the complementary answer. The continuation selects the species to which tereifa is a distinct prohibition. The text’s alternative routes are not simultaneous rules. -/
namespace Talmud.FatOfACarcassAndPreviousFitness
open Catalog

def paragraph1 : List String := ["האי", "נמי", "תיפוק", "לי", "(ויקרא", "ז,", "כד)", "מוחלב", "נבלה"]
def paragraph2 : List String := ["מי", "שאיסורו", "משום", "בל", "תאכל", "חלב", "נבלה", "יצאתה", "זו", "שאין", "איסורה", "משום", "בל", "תאכל", "[חלב", "נבלה]", "אלא", "משום", "טמא"]
def paragraph3 : List String := ["אלא", "האי", "טריפה", "מיבעי", "לאיתויי", "חיה", "סלקא", "דעתך", "אמינא", "מי", "שחלבה", "אסור", "ובשרה", "מותר", "יצאת", "זו", "שחלבה", "ובשרה", "מותר", "קמ\"ל"]
def paragraph4 : List String := ["א\"ל", "מאי", "שנא", "טמאה", "דאין", "חלבה", "חלוק", "מבשרה", "חיה", "נמי", "אין", "חלבה", "חלוק", "מבשרה", "ועוד", "הכתיב", "(ויקרא", "ז,", "כד)", "ואכל", "לא", "תאכלוהו"]
def paragraph6 : List String := ["אי", "הכי", "האי", "נמי", "מיבעי", "שלא", "תאמר", "הואיל", "ועוף", "טמא", "אסור", "באכילה", "וטריפה", "אסורה", "באכילה", "מה", "עוף", "טמא", "אינו", "מטמא", "אף", "טריפה", "אינה", "מטמאה"]
def paragraph7 : List String := ["ועוד", "מי", "איכא", "למילף", "טרפה", "מטמאה", "טמאה", "לא", "היתה", "לה", "שעת", "הכושר", "טריפה", "היתה", "לה", "שעת", "הכושר", "וכי", "תימא", "טריפה", "מבטן", "מאי", "איכא", "למימר", "במינה", "מיהא", "איכא"]
def paragraph15 : List String := ["ותיפוק", "לי", "מקרא", "קמא", "מדאפקיה", "רחמנא", "בלשון", "אכילה"]
def paragraph16 : List String := ["חד", "לשיעור", "אכילה", "בכזית", "וחד", "לשיעור", "אכילה", "בכדי", "אכילת", "פרס"]
def paragraph17 : List String := ["ס\"ד", "אמינא", "הואיל", "וחידוש", "הוא", "יותר", "מכדי", "אכילת", "פרס", "נמי", "ליטמא", "קמ\"ל"]
def paragraph18 : List String := ["תנו", "רבנן", "(ויקרא", "ז,", "כד)", "\"וחלב", "נבלה", "וחלב", "טרפה\"", "--", "בחלב", "בהמה", "טהורה", "הכתוב", "מדבר"]
def paragraph19 : List String := ["אתה", "אומר", "בחלב", "בהמה", "טהורה", "הכתוב", "מדבר", "או", "אינו", "אלא", "בחלב", "בהמה", "טמאה"]
def paragraph20 : List String := ["אמרת", "טיהר", "מכלל", "שחוטה", "וטיהר", "מכלל", "חלב.", "מה", "כשטיהר", "מכלל", "שחוטה", "בטהורה", "ולא", "בטמאה", "אף", "כשטיהר", "מכלל", "חלב", "בטהורה", "ולא", "בטמאה"]
def paragraph21 : List String := ["או", "כלך", "לדרך", "זו", "טיהר", "מכלל", "נבילה", "וטיהר", "מכלל", "חלב.", "מה", "כשטיהר", "מכלל", "נבילה", "בטמאה", "ולא", "בטהורה,", "אף", "כשטיהר", "מכלל", "חלב", "בטמאה", "ולא", "בטהורה"]
def paragraph22 : List String := ["אמרת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph7 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context69bp17 : List String := ["דתניא", "רבי", "יהודה", "אומר", "יכול", "תהא", "נבלת", "עוף", "טמא", "מטמאה", "בגדים", "אבית", "הבליעה", "ת\"ל", "(ויקרא", "כב,", "ח)", "נבלה", "וטרפה", "לא", "יאכל", "מי", "שאיסורו", "משום", "בל", "תאכל", "נבילה", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "נבילה", "אלא", "משום", "בל", "תאכל", "טמא"]
def context70ap5 : List String := ["אלא", "אמר", "אביי", "טריפה", "לגופיה", "איצטריך", "שלא", "תאמר", "הואיל", "וטמאה", "אסורה", "מחיים", "וטריפה", "אסורה", "מחיים", "מה", "טמאה", "חלבה", "טמא", "אף", "טריפה", "חלבה", "טמא"]
def context70ap14 : List String := ["ורבי", "מאיר", "האי", "נבלה", "מאי", "עביד", "לה", "לשיעור", "אכילה", "בכזית"]
def context70bp1 : List String := ["כשבא", "בדרך", "זו", "היא", "בטהורה", "כשבא", "בדרך", "זו", "היא", "בטמאה", "ת\"ל", "טריפה", "מי", "שיש", "במינה", "טריפה"]
def distinctBan (speciesAllowed carcass : Bool) := speciesAllowed && carcass
def separateFat (meatAllowed fatAllowed : Bool) := meatAllowed != fatAllowed
def fitness (ownPast speciesPast : Bool) := ownPast || speciesPast
abbrev withinMeasure (n olive elapsed window : Nat) := olive ≤ n ∧ elapsed ≤ window
def pureFat (fromSlaughter kosher : Bool) := fromSlaughter == kosher
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context69bp17.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «abaye» then decide ((context70ap5.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-meir» then decide ((context70ap14.drop 0).take 2 = ["ורבי", "מאיר"]) else
  false

theorem carcassTerm (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 2 = ["מוחלב", "נבלה"] ∧
     (words.drop 18).take 10 = ["שאין", "איסורה", "משום", "בל", "תאכל", "[חלב", "נבלה]", "אלא", "משום", "טמא"]) ∧
    (distinctBan s true = s ∧ distinctBan false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem wildAnimal  :
    ((words.drop 32).take 2 = ["לאיתויי", "חיה"] ∧
     (words.drop 44).take 3 = ["שחלבה", "ובשרה", "מותר"] ∧
     (words.drop 56).take 6 = ["חיה", "נמי", "אין", "חלבה", "חלוק", "מבשרה"]) ∧
    (separateFat true true = separateFat false false ∧ separateFat true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem previousFitness (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 85).take 9 = ["מה", "עוף", "טמא", "אינו", "מטמא", "אף", "טריפה", "אינה", "מטמאה"] ∧
     (words.drop 106).take 5 = ["טריפה", "היתה", "לה", "שעת", "הכושר"] ∧
     (words.drop 113).take 2 = ["טריפה", "מבטן"] ∧
     (words.drop 118).take 3 = ["במינה", "מיהא", "איכא"]) ∧
    (fitness false s = s ∧ fitness false true ≠ fitness false false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem measure (o w : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 125).take 4 = ["מדאפקיה", "רחמנא", "בלשון", "אכילה"] ∧
     (words.drop 129).take 10 = ["חד", "לשיעור", "אכילה", "בכזית", "וחד", "לשיעור", "אכילה", "בכדי", "אכילת", "פרס"] ∧
     (words.drop 144).take 6 = ["יותר", "מכדי", "אכילת", "פרס", "נמי", "ליטמא"]) ∧
    (withinMeasure o o w w ∧ ¬ withinMeasure o o (w+1) w) := by
  refine ⟨by decide, ?_⟩
  unfold withinMeasure; omega

theorem firstAnalogy (k : Bool) :
    ((words.drop 161).take 5 = ["בחלב", "בהמה", "טהורה", "הכתוב", "מדבר"] ∧
     (words.drop 173).take 6 = ["או", "אינו", "אלא", "בחלב", "בהמה", "טמאה"] ∧
     (words.drop 186).take 7 = ["מה", "כשטיהר", "מכלל", "שחוטה", "בטהורה", "ולא", "בטמאה"]) ∧
    (pureFat true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem secondAnalogy (k : Bool) :
    ((words.drop 200).take 4 = ["או", "כלך", "לדרך", "זו"] ∧
     (words.drop 210).take 7 = ["מה", "כשטיהר", "מכלל", "נבילה", "בטמאה", "ולא", "בטהורה,"] ∧
     (words.drop 224).take 1 = ["אמרת"]) ∧
    (((context70bp1.drop 10).take 6 = ["ת\"ל", "טריפה", "מי", "שיש", "במינה", "טריפה"]) ∧ (pureFat true k ≠ pureFat false k ∧ pureFat true k = distinctBan k true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FatOfACarcassAndPreviousFitness
