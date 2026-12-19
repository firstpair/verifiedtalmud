import VerifiedTalmud.Catalog
/-! 78b:1–3, 78b:7–8, 78b:9–10, 78b:11–12. For the Rabbis, the singular forms can separate the animals and pairs. This leaves or available to include a hybrid despite the usual reading of seh. Assume parentage is known. Compare application of the same-day slaughter prohibition in each case, with the mother bird as the proposed parallel. A prepared nest is exempt. A kept female animal is still covered. The analogy is invoked only to select sex after reading the text as singling out one parent. Encode the argument’s premise that the young follow their mother but not their father. This relation selects the maternal case despite the grammatical masculine. -/
namespace Talmud.SpeciesAndTheFollowingYoung
open Catalog

def paragraph1 : List String := ["זה", "בנה", "אב", "כל", "מקום", "שנאמר", "שה", "אינו", "אלא", "להוציא", "את", "הכלאים", "אמר", "קרא", "או", "לרבות", "את", "הכלאים"]
def paragraph2 : List String := ["האי", "או", "מיבעי", "ליה", "לחלק", "דס\"ד", "אמינא", "עד", "דשחיט", "שור", "ובנו", "שה", "ובנו", "לא", "מיחייב", "קמ\"ל", "לחלק", "מבנו", "נפקא"]
def paragraph3 : List String := ["ואכתי", "מיבעי", "ליה", "לכדתניא", "אילו", "נאמר", "שור", "ושה", "ובנו", "הייתי", "אומר", "עד", "שישחוט", "שור", "ושה", "ובנו", "ת\"ל", "(ויקרא", "כב,", "כח)", "שור", "או", "שה", "אותו", "ואת", "בנו", "מאי", "לאו", "מאו", "נפקא", "ליה", "לא", "מאותו"]
def paragraph7 : List String := ["מאי", "חנניה", "ומאי", "רבנן", "דתניא", "אותו", "ואת", "בנו", "נוהג", "בנקבות", "ואינו", "נוהג", "בזכרים", "חנניה", "אומר", "נוהג", "בין", "בזכרים", "ובין", "בנקבות"]
def paragraph8 : List String := ["מ\"ט", "דרבנן", "דתניא", "יכול", "יהא", "אותו", "ואת", "בנו", "נוהג", "בין", "בזכרים", "ובין", "בנקבות", "ודין", "הוא", "חייב", "כאן", "וחייב", "באם", "על", "הבנים", "מה", "כשחייב", "באם", "על", "הבנים", "בנקבות", "ולא", "בזכרים", "אף", "כשחייב", "כאן", "בנקבות", "ולא", "בזכרים"]
def paragraph9 : List String := ["לא", "אם", "אמרת", "באם", "על", "הבנים", "שכן", "לא", "עשה", "בה", "מזומן", "כשאינו", "מזומן", "תאמר", "באותו", "ואת", "בנו", "שעשה", "בו", "מזומן", "כשאינו", "מזומן"]
def paragraph10 : List String := ["ת\"ל", "אותו", "א'", "ולא", "ב'", "אחר", "שחלק", "הכתוב", "זכיתי", "לדין", "חייב", "כאן", "וחייב", "באם", "על", "הבנים", "מה", "כשחייב", "באם", "על", "הבנים", "בנקבות", "ולא", "בזכרים", "אף", "כשחייב", "כאן", "בנקבות", "ולא", "בזכרים"]
def paragraph11 : List String := ["ואם", "נפשך", "לומר", "בנו", "מי", "שבנו", "כרוך", "אחריו", "יצא", "זכר", "שאין", "בנו", "כרוך", "אחריו"]
def paragraph12 : List String := ["מה", "אם", "נפשך", "לומר", "וכי", "תימא", "אותו", "זכר", "משמע", "הרי", "הוא", "אומר", "בנו", "מי", "שבנו", "כרוך", "אחריו", "יצא", "זכר", "שאין", "בנו", "כרוך", "אחריו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context78ap19 : List String := ["ועוד", "שה", "כתיב", "ואמר", "רבא"]
def included (hybrid orExtends : Bool) := !hybrid || orExtends
def covered (hananya mother : Bool) := hananya || mother
def nest (prepared mother : Bool) := !prepared && mother
def parentFromYoung (followsMother followsFather : Bool) := (followsMother,followsFather)

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 83).take 3 = ["חנניה", "אומר", "נוהג"]) else
  false

theorem freeDisjunction  :
    ((words.drop 14).take 4 = ["או", "לרבות", "את", "הכלאים"] ∧
     (words.drop 34).take 3 = ["לחלק", "מבנו", "נפקא"] ∧
     (words.drop 68).take 2 = ["לא", "מאותו"]) ∧
    (((context78ap19.drop 1).take 4 = ["שה", "כתיב", "ואמר", "רבא"]) ∧ (included true false = false ∧ included true true = true ∧ included false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem paternalCase (mother : Bool) :
    (inPassage «hananyah» = true ∧
     (words.drop 83).take 7 = ["חנניה", "אומר", "נוהג", "בין", "בזכרים", "ובין", "בנקבות"] ∧
     (words.drop 111).take 5 = ["מה", "כשחייב", "באם", "על", "הבנים"]) ∧
    (covered true mother ≠ covered false mother ↔ mother = false) := by
  refine ⟨by decide, ?_⟩
  cases mother <;> decide

theorem preparedNest  :
    ((words.drop 132).take 6 = ["לא", "עשה", "בה", "מזומן", "כשאינו", "מזומן"] ∧
     (words.drop 152).take 5 = ["אחר", "שחלק", "הכתוב", "זכיתי", "לדין"]) ∧
    (nest true true ≠ covered false true ∧ nest false true = covered false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem following  :
    ((words.drop 181).take 4 = ["מי", "שבנו", "כרוך", "אחריו"] ∧
     (words.drop 197).take 3 = ["אותו", "זכר", "משמע"]) ∧
    (parentFromYoung true false = (covered false true,covered false false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeciesAndTheFollowingYoung
