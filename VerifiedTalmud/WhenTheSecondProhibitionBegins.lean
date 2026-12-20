import VerifiedTalmud.Catalog
/-! 100b:4–5, 100b:6, 100b:9–10, 100b:11–12, 100b:13. The teaching of Rabbi Yehuda uses the ground of exclusion. With a prior species prohibition the carcass ground does not supply the stated impurity result. Compare that restricted reading to applying it for every carcass. Count one sinew ground plus the proposed additional species ground. The following dispute with Rabbi Shimon supplies a test. Both the flavor premise and the added prohibition are needed to reach two in this explanation. The reply confines the fetal exception to an otherwise permitted species. Compare this provisional answer with a blanket fetal exemption. They diverge only in the non-kosher case. Represent the textual counterexample by an earlier established species restriction than the appearance of sinews. In that order simultaneity is impossible and a rule admitting only equal or earlier onset cannot support the extra layer. The response invokes wider scope and points to the children of Jacob in the mishna. Treat the claimed scope as a premise of that argument. Only in the strictly later case can it change the result. -/
namespace Talmud.WhenTheSecondProhibitionBegins
open Catalog

def paragraph4 : List String := ["גמ׳", "וסבר", "ר'", "יהודה", "איסור", "חל", "על", "איסור", "והתניא", "ר'", "יהודה", "אומר", "יכול", "תהא", "נבלת", "עוף", "טמא", "מטמא", "בגדים", "בבית", "הבליעה"]
def paragraph5 : List String := ["תלמוד", "לומר", "(ויקרא", "כב,", "ח)", "נבלה", "וטרפה", "לא", "יאכל", "לטמאה", "בה", "מי", "שאיסורו", "משום", "בל", "תאכל", "נבלה", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "נבלה", "אלא", "משום", "בל", "תאכל", "טמאה"]
def paragraph6 : List String := ["וכי", "תימא", "קסבר", "אין", "בגידין", "בנותן", "טעם", "ובטמאה", "נמי", "איסור", "גיד", "איכא", "איסור", "טומאה", "ליכא"]
def paragraph9 : List String := ["ומי", "מצית", "אמרת", "נוהג", "בשליל", "והתנן", "נוהג", "בשליל", "ר'", "יהודה", "אומר", "אינו", "נוהג", "בשליל", "וחלבו", "מותר"]
def paragraph10 : List String := ["הני", "מילי", "גבי", "טהורה", "דרחמנא", "אמר", "(דברים", "יד,", "ו)", "כל", "בבהמה", "תאכלו", "אבל", "בטמאה", "נוהג"]
def paragraph11 : List String := ["ומי", "מצית", "אמרת", "דתרוייהו", "בהדי", "הדדי", "קאתו", "והתנן", "על", "אלו", "טומאות", "הנזיר", "מגלח", "על", "המת", "ועל", "כזית", "מן", "המת"]
def paragraph12 : List String := ["וקשיא", "לן", "על", "כזית", "מן", "המת", "מגלח", "על", "המת", "כולו", "לא", "כ\"ש", "וא\"ר", "יוחנן", "לא", "נצרכא", "אלא", "לנפל", "שלא", "נתקשרו", "אבריו", "בגידין", "אלמא", "איסור", "טומאה", "קדים"]
def paragraph13 : List String := ["אע\"ג", "דאיסור", "טומאה", "קדים", "אתי", "איסור", "גיד", "חייל", "עליה", "שכן", "איסורו", "נוהג", "בבני", "נח"]
def context100bp4 : List String := ["גמ׳", "וסבר", "ר'", "יהודה", "איסור", "חל", "על", "איסור", "והתניא", "ר'", "יהודה", "אומר", "יכול", "תהא", "נבלת", "עוף", "טמא", "מטמא", "בגדים", "בבית", "הבליעה"]
def context100bp7 : List String := ["וסבר", "ר'", "יהודה", "אין", "בגידין", "בנותן", "טעם", "והתניא", "האוכל", "גיד", "הנשה", "של", "בהמה", "טמאה", "ר'", "יהודה", "מחייב", "שתים", "ור\"ש", "פוטר"]
def context100bp12 : List String := ["וקשיא", "לן", "על", "כזית", "מן", "המת", "מגלח", "על", "המת", "כולו", "לא", "כ\"ש", "וא\"ר", "יוחנן", "לא", "נצרכא", "אלא", "לנפל", "שלא", "נתקשרו", "אבריו", "בגידין", "אלמא", "איסור", "טומאה", "קדים"]
def context100bp14 : List String := ["דיקא", "נמי", "דקתני", "א\"ר", "יהודה", "והלא", "מבני", "יעקב", "נאסר", "גיד", "הנשה", "ועדיין", "בהמה", "טמאה", "מותרת", "להם"]
def context100bp8 : List String := ["לעולם", "קסבר", "יש", "בגידין", "בנותן", "טעם", "וקסבר", "נוהג", "בשליל", "דאיסור", "גיד", "ואיסור", "טומאה", "בהדי", "הדדי", "קאתי"]
def context100bp3 : List String := ["מתני׳", "נוהג", "בטהורה", "ואינו", "נוהג", "בטמאה", "רבי", "יהודה", "אומר", "אף", "בטמאה", "אמר", "ר'", "יהודה", "והלא", "מבני", "יעקב", "נאסר", "גיד", "הנשה", "ועדיין", "בהמה", "טמאה", "מותרת", "להן", "אמרו", "לו", "בסיני", "נאמר", "אלא", "שנכתב", "במקומו:"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def counted (flavor secondRule : Bool) := 1 + (flavor && secondRule).toNat
def fetal (permittedSpecies : Bool) := !permittedSpecies
def layers (first later : Nat) (wider : Bool) := later ≤ first ∨ wider = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context100bp4.drop 3).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context100bp7.drop 18).take 1 = ["ור\"ש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context100bp12.drop 13).take 1 = ["יוחנן"]) else
  if p = «jacob» then decide ((context100bp14.drop 7).take 1 = ["יעקב"]) else
  false

theorem carcass (carcass already : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["איסור", "חל", "על", "איסור"] ∧
     (words.drop 46).take 5 = ["אלא", "משום", "בל", "תאכל", "טמאה"]) ∧
    (((carcass && !already) ≠ carcass ↔ already = true ∧ carcass = true)) := by
  refine ⟨by decide, ?_⟩
  cases carcass <;> cases already <;> decide

theorem flavor (flavor extra : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context100bp7.drop 16).take 2 = ["מחייב", "שתים"] ∧
     (words.drop 54).take 4 = ["אין", "בגידין", "בנותן", "טעם"] ∧
     (words.drop 60).take 6 = ["איסור", "גיד", "איכא", "איסור", "טומאה", "ליכא"]) ∧
    (counted flavor extra = 2 ↔ flavor = true ∧ extra = true) := by
  refine ⟨by decide, ?_⟩
  cases flavor <;> cases extra <;> decide

theorem fetalScope (clean : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context100bp8.drop 13).take 3 = ["בהדי", "הדדי", "קאתי"] ∧
     (words.drop 77).take 3 = ["אינו", "נוהג", "בשליל"] ∧
     (words.drop 94).take 3 = ["אבל", "בטמאה", "נוהג"]) ∧
    (fetal clean ≠ false ↔ clean = false) := by
  refine ⟨by decide, ?_⟩
  cases clean <;> decide

theorem earlier (species sinew : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context100bp8.drop 13).take 3 = ["בהדי", "הדדי", "קאתי"] ∧
     (words.drop 97).take 7 = ["ומי", "מצית", "אמרת", "דתרוייהו", "בהדי", "הדדי", "קאתו"] ∧
     (words.drop 133).take 9 = ["לנפל", "שלא", "נתקשרו", "אבריו", "בגידין", "אלמא", "איסור", "טומאה", "קדים"]) ∧
    (species < sinew → (species ≠ sinew ∧ ¬layers species sinew false)) := by
  refine ⟨by decide, ?_⟩
  simp [layers]
  omega

theorem broader (s t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «jacob» = true ∧
     (context100bp3.drop 15).take 5 = ["מבני", "יעקב", "נאסר", "גיד", "הנשה"] ∧
     (words.drop 142).take 4 = ["אע\"ג", "דאיסור", "טומאה", "קדים"] ∧
     (words.drop 151).take 5 = ["שכן", "איסורו", "נוהג", "בבני", "נח"]) ∧
    ((layers s t true ∧ ¬layers s t false) ↔ s < t) := by
  refine ⟨by decide, ?_⟩
  simp [layers]

end Talmud.WhenTheSecondProhibitionBegins
