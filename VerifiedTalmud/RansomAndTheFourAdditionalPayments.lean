import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26a:7–8, 26a:9–10, 26a:11–12, 26a:13, 26a:16–18, 26a:19, 26a:22–23. Restrict the comparison to a person and a qualifying ox in the cases posed. The cited restriction excludes the person even where those four payments apply. The reverse inference fails on the personal-injury wording. Take the ox owner’s ransom obligation as given for the qualifying death case. Both are treated as customary in the proposed comparison. Goring in the argument has harmful intent and trampling lacks it. Test whether that difference is necessary to eligibility. Compare the full amount in the injured party’s courtyard with Rabbi Yosei HaGelili’s proposed public half-ransom baseline. Fix an even amount. Against Rav Shimi’s damages analogy, record the cited overlapping categories as one for Fire, two for Pit and three for a person. Even hidden vessels leave one comparison with a category lacking ransom. Rav Aḥa reinforces the argument to Ravina. Assume Rabbi Tarfon needs one of the two proposed bases, damages or ransom for trampling. Elimination then requires the latter. The first component represents full ordinary loss. The second indicates only whether the stated accident or sleep exclusion of the four additional heads is absent, leaving other requirements open. -/
namespace Talmud.RansomAndTheFourAdditionalPayments
open Catalog

def paragraph7 : List String := ["ויהא", "אדם", "חייב", "בכופר", "מק\"ו", "ומה", "שור", "שאינו", "חייב", "בארבעה", "דברים", "חייב", "בכופר", "אדם", "שחייב", "בארבעה", "דברים", "אינו", "דין", "שיהא", "חייב", "בכופר"]
def paragraph8 : List String := ["אמר", "קרא", "(שמות", "כא,", "ל)", "ככל", "אשר", "יושת", "עליו", "עליו", "ולא", "על", "אדם"]
def paragraph9 : List String := ["ויהא", "שור", "חייב", "בארבעה", "דברים", "מק\"ו", "ומה", "אדם", "שאינו", "חייב", "בכופר", "חייב", "בארבעה", "דברים", "שור", "שחייב", "בכופר", "אינו", "דין", "שיהא", "חייב", "בארבעה", "דברים"]
def paragraph10 : List String := ["אמר", "קרא", "(ויקרא", "כד,", "יט)", "איש", "בעמיתו", "ולא", "שור", "בעמיתו"]
def paragraph11 : List String := ["איבעיא", "להו", "רגל", "שדרסה", "על", "גבי", "תינוק", "בחצר", "הניזק", "מהו", "שתשלם", "כופר", "מי", "אמרינן", "מידי", "דהוה", "אקרן", "קרן", "כיון", "דעבד", "תרי", "ותלתא", "זמני", "אורחיה", "הוא", "ומשלם", "כופר", "ה\"נ", "לא", "שנא"]
def paragraph12 : List String := ["או", "דלמא", "קרן", "כוונתו", "להזיק", "האי", "אין", "כוונתו", "להזיק"]
def paragraph13 : List String := ["ת\"ש", "הכניס", "שורו", "לחצר", "בעל", "הבית", "שלא", "ברשות", "ונגחו", "לבעל", "הבית", "ומת", "השור", "בסקילה", "ובעליו", "בין", "תם", "בין", "מועד", "משלם", "כופר", "שלם", "דברי", "ר'", "טרפון"]
def paragraph16 : List String := ["ולפרוך", "מה", "לניזקין", "דרגל", "שכן", "ישנן", "באש", "מטמון"]
def paragraph17 : List String := ["מה", "לטמון", "שכן", "ישנו", "בבור", "מכלים"]
def paragraph18 : List String := ["מה", "לכלים", "שישנן", "באש", "מכלים", "טמונים", "מה", "לכלים", "טמונים", "שישנן", "באדם"]
def paragraph19 : List String := ["אלא", "לאו", "ש\"מ", "מכופר", "דרגל", "מייתי", "לה", "אלמא", "איכא", "כופר", "ברגל", "ש\"מ"]
def paragraph22 : List String := ["מתני׳", "אדם", "מועד", "לעולם", "בין", "שוגג", "בין", "מזיד", "בין", "ער", "בין", "ישן", "סימא", "את", "עין", "חבירו", "ושיבר", "את", "הכלים", "משלם", "נזק", "שלם:"]
def paragraph23 : List String := ["גמ׳", "קתני", "סימא", "את", "עין", "חבירו", "דומיא", "דשיבר", "את", "הכלים", "מה", "התם", "נזק", "אין", "ארבעה", "דברים", "לא", "אף", "סימא", "את", "עין", "חבירו", "נזק", "אין", "ארבעה", "דברים", "לא"]
def context26ap14 : List String := ["כופר", "שלם", "בתם", "לרבי", "טרפון", "מנא", "ליה", "לאו", "משום", "דסבר", "ליה", "כרבי", "יוסי", "הגלילי", "דאמר", "תם", "משלם", "חצי", "כופר", "ברה\"ר", "ומייתי", "לה", "מק\"ו", "מרגל", "אלמא", "איכא", "כופר", "ברגל"]
def context26ap15 : List String := ["אמר", "רב", "שימי", "מנהרדעא", "תנא", "מניזקין", "דרגל", "מייתי", "לה"]
def context26ap20 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "ה\"נ", "מסתברא", "דאיכא", "כופר", "ברגל", "דאי", "ס\"ד", "ליכא", "כופר", "ברגל", "ותנא", "מניזקין", "דרגל", "מייתי", "לה", "לפרוך", "מה", "לניזקין", "דרגל", "שכן", "ישנן", "ברגל"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph22 ++ paragraph23

inductive Analogy where
  | ordinary | concealed | vessels | hiddenVessels
  deriving DecidableEq
def ransom (person : Bool) := !person
def four (person : Bool) := person
def deemed (habitual intended requireIntent : Bool) := habitual && (!requireIntent || intended)
def counterexample : Analogy → Nat
  | .ordinary => 1
  | .concealed => 2
  | .vessels => 1
  | .hiddenVessels => 3
def personal (accidental asleep : Bool) (damage : Nat) := (damage, !(accidental || asleep))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 129).take 3 = ["דברי", "ר'", "טרפון"]) else
  if p = «rabbi-yose-hagelili» then decide ((context26ap14.drop 11).take 3 = ["כרבי", "יוסי", "הגלילי"]) else
  if p = «rav-shimi-of-nehardea» then decide ((context26ap15.drop 1).take 3 = ["רב", "שימי", "מנהרדעא"]) else
  if p = «rav-aha-of-difti» then decide ((context26ap20.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((context26ap20.drop 4).take 1 = ["לרבינא"]) else
  false

theorem firstDirection (person : Bool) :
    ((words.drop 13).take 9 = ["אדם", "שחייב", "בארבעה", "דברים", "אינו", "דין", "שיהא", "חייב", "בכופר"] ∧
     (words.drop 31).take 4 = ["עליו", "ולא", "על", "אדם"]) ∧
    (four person = true → ransom person = false) := by
  refine ⟨by decide, ?_⟩
  cases person <;> decide

theorem reverse (person : Bool) :
    ((words.drop 49).take 9 = ["שור", "שחייב", "בכופר", "אינו", "דין", "שיהא", "חייב", "בארבעה", "דברים"] ∧
     (words.drop 63).take 5 = ["איש", "בעמיתו", "ולא", "שור", "בעמיתו"]) ∧
    (ransom person = true → four person = false) := by
  refine ⟨by decide, ?_⟩
  cases person <;> decide

theorem purpose (requireIntent : Bool) :
    ((words.drop 70).take 7 = ["רגל", "שדרסה", "על", "גבי", "תינוק", "בחצר", "הניזק"] ∧
     (words.drop 100).take 7 = ["קרן", "כוונתו", "להזיק", "האי", "אין", "כוונתו", "להזיק"]) ∧
    ((deemed true true requireIntent ≠ deemed true false requireIntent ↔ requireIntent = true)) := by
  refine ⟨by decide, ?_⟩
  cases requireIntent <;> decide

theorem tarfon (full half : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (context26ap14.drop 15).take 5 = ["תם", "משלם", "חצי", "כופר", "ברה\"ר"] ∧
     (words.drop 122).take 10 = ["בין", "תם", "בין", "מועד", "משלם", "כופר", "שלם", "דברי", "ר'", "טרפון"]) ∧
    (full = 2*half → full-half = half ∧ (half < full ↔ 0 < half)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem objections (a : Analogy) :
    (inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 133).take 7 = ["מה", "לניזקין", "דרגל", "שכן", "ישנן", "באש", "מטמון"] ∧
     (words.drop 140).take 6 = ["מה", "לטמון", "שכן", "ישנו", "בבור", "מכלים"] ∧
     (words.drop 146).take 11 = ["מה", "לכלים", "שישנן", "באש", "מכלים", "טמונים", "מה", "לכלים", "טמונים", "שישנן", "באדם"]) ∧
    (1 ≤ counterexample a ∧ counterexample a ≤ 3 ∧ (counterexample a = 3 ↔ a = .hiddenVessels)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem elimination (ordinary tramplingRansom : Bool) :
    (inPassage «rav-shimi-of-nehardea» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 157).take 12 = ["אלא", "לאו", "ש\"מ", "מכופר", "דרגל", "מייתי", "לה", "אלמא", "איכא", "כופר", "ברגל", "ש\"מ"]) ∧
    ((ordinary || tramplingRansom) = true → ordinary = false → tramplingRansom = true) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> cases tramplingRansom <;> decide

theorem basicDamage (inadvertent sleeping : Bool) (d : Nat) :
    ((words.drop 170).take 11 = ["אדם", "מועד", "לעולם", "בין", "שוגג", "בין", "מזיד", "בין", "ער", "בין", "ישן"] ∧
     (words.drop 203).take 5 = ["נזק", "אין", "ארבעה", "דברים", "לא"]) ∧
    ((personal inadvertent sleeping d).1 = d ∧ ((personal inadvertent sleeping d).2 = false ↔ inadvertent = true ∨ sleeping = true)) := by
  refine ⟨by decide, ?_⟩
  cases inadvertent <;> cases sleeping <;> simp [personal]

end Talmud.RansomAndTheFourAdditionalPayments
