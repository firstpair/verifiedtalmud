import VerifiedTalmud.Catalog
/-! 91b:3–6, 91b:7, 91b:14–15, 91b:16. Among these kinds take burnt and peace offerings as possible vows or gifts. Test the type, even though this particular nazirite brings it by obligation. Neither a sin nor a guilt offering passes. Represent Abaye’s separate proof from Rabbi Natan and Rava’s criterion of three needed inclusions as independent tests. A separate proof for childbirth and a need for three inclusions in purification leave the disputed word available for purification. Under the two tentative limits a festival covers communal offerings and childbirth supplies a case without a fixed date. Rav Sheshet’s case fills the omitted combination. Follow Rabbi Yoḥanan’s separate category for a palgas. The pair tracks using ram libations and counting as a ram for the vow. -/
namespace Talmud.TheRamAndTheIntermediateAnimal
open Catalog

def paragraph3 : List String := ["זבח", "זו", "חטאת", "מצורע", "ואימא", "זו", "חטאת", "ואשם", "דנזיר"]
def paragraph4 : List String := ["לא", "סלקא", "דעתך", "דתניא", "(במדבר", "ו,", "טו)", "ומנחתם", "ונסכיהם", "בעולתו", "ובשלמיו", "הכתוב", "מדבר"]
def paragraph5 : List String := ["אתה", "אומר", "בעולתו", "ובשלמיו", "או", "אינו", "אלא", "אפילו", "חטאת", "תלמוד", "לאמר", "(במדבר", "ו,", "יז)", "ואת", "האיל", "יעשה", "זבח", "שלמים", "ומנחתו", "ונסכו"]
def paragraph6 : List String := ["איל", "בכלל", "היה", "ולמה", "יצא", "להקיש", "אליו", "מה", "איל", "מיוחד", "בא", "בנדר", "ונדבה", "אף", "כל", "בא", "בנדר", "ונדבה"]
def paragraph7 : List String := ["עולה", "זו", "עולת", "מצורע", "ואימא", "זו", "עולת", "יולדת"]
def paragraph14 : List String := ["ומאי", "שנא", "מעולת", "יולדת"]
def paragraph15 : List String := ["סלקא", "דעתך", "אמינא", "הני", "מילי", "דבר", "שאין", "קבוע", "לו", "זמן", "אבל", "דבר", "שקבוע", "לו", "זמן", "אימא", "לא", "קמ\"ל"]
def paragraph16 : List String := ["או", "לאיל", "למה", "לי", "לרבות", "את", "הפלגס"]
def context91bp8 : List String := ["אמר", "אביי", "עולת", "יולדת", "מסיפא", "דקרא", "נפקא"]
def context91bp9 : List String := ["דתניא", "רבי", "נתן", "אומר", "לכבש", "זו", "עולת", "יולדת", "האחד", "זה", "אחד", "עשר", "של", "מעשר", "[שקרב", "שלמים]"]
def context91bp11 : List String := ["רבא", "אמר", "איזהו", "דבר", "שצריך", "שלשה", "רבויין", "הוי", "אומר", "זו", "מצורע"]
def context91bp12 : List String := ["לאיל", "למה", "לי", "אמר", "רב", "ששת", "לרבות", "אילו", "של", "אהרן"]
def context91bp17 : List String := ["הניחא", "לר'", "יוחנן", "דאמר", "בריה", "הוא", "דתנן", "הקריבו", "מביא", "עליו", "נסכי", "איל", "ואינו", "עולה", "לו", "מזבחו", "ואמר", "ר'", "יוחנן", "או", "לאיל", "לרבות", "את", "הפלגס"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph14 ++ paragraph15 ++ paragraph16

def optionalKind (burnt peace : Bool) := burnt || peace
def narrowReading (communal fixed : Bool) := communal || !fixed
def countsAsRam (ordinaryRam intermediate : Bool) :=
  (ordinaryRam || intermediate, ordinaryRam)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context91bp8.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-natan-habavli» then decide ((context91bp9.drop 0).take 3 = ["דתניא", "רבי", "נתן"]) else
  if p = «rava» then decide ((context91bp11.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-sheshet» then decide ((context91bp12.drop 3).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «aaron» then decide ((context91bp12.drop 6).take 4 = ["לרבות", "אילו", "של", "אהרן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context91bp17.drop 18).take 6 = ["יוחנן", "או", "לאיל", "לרבות", "את", "הפלגס"]) else
  false

theorem nazirite (b s : Bool) :
    ((words.drop 4).take 5 = ["ואימא", "זו", "חטאת", "ואשם", "דנזיר"] ∧
     (words.drop 18).take 4 = ["בעולתו", "ובשלמיו", "הכתוב", "מדבר"] ∧
     (words.drop 36).take 5 = ["ואת", "האיל", "יעשה", "זבח", "שלמים"] ∧
     (words.drop 50).take 6 = ["מה", "איל", "מיוחד", "בא", "בנדר", "ונדבה"]) ∧
    (optionalKind b s = false ↔ b = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem afterBirth (hasOther needsThree : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     (words.drop 65).take 4 = ["ואימא", "זו", "עולת", "יולדת"]) ∧
    ((hasOther && needsThree) = true ↔ hasOther = true ∧ needsThree = true) := by
  refine ⟨by decide, ?_⟩
  cases hasOther <;> cases needsThree <;> decide

theorem appointment (c t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 69).take 4 = ["ומאי", "שנא", "מעולת", "יולדת"] ∧
     (words.drop 83).take 7 = ["אבל", "דבר", "שקבוע", "לו", "זמן", "אימא", "לא"]) ∧
    (narrowReading c t = false ↔ c = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem intermediate (r i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context91bp17.drop 8).take 8 = ["מביא", "עליו", "נסכי", "איל", "ואינו", "עולה", "לו", "מזבחו"] ∧
     (words.drop 91).take 7 = ["או", "לאיל", "למה", "לי", "לרבות", "את", "הפלגס"]) ∧
    ((countsAsRam r i).1 ≠ (countsAsRam r i).2 ↔ r = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.TheRamAndTheIntermediateAnimal
