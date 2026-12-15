import VerifiedTalmud.Catalog
/-! 49a:2–4. The flags mark that the drainpipes are hollow and that Rabbi Yosei’s view is followed. Then they descend to the depths, as in “and he also hewed a vat therein”. Rabbi Yosei in a baraita is the Tanna Rabbi Yosei ben Ḥalafta. Rabbah bar bar Ḥana and Rabbi Yoḥanan open the span; Rabbi Elazar bar Tzadok is left unnamed because the catalog has two identical entries. Once in seventy years; in a hundred and forty years that is twice. -/
namespace Talmud.DrainpipesFromCreationToTheDepths
open Catalog

def paragraph2 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "שיתין", "מששת", "ימי", "בראשית", "נבראו", "שנאמר", "(שיר", "השירים", "ז,", "ב)", "חמוקי", "ירכיך", "כמו", "חלאים", "מעשה", "ידי", "אמן", "חמוקי", "ירכיך", "אלו", "השיתין", "כמו", "חלאים", "שמחוללין", "ויורדין", "עד", "התהום", "מעשה", "ידי", "אמן", "זו", "מעשה", "ידי", "אומנותו", "של", "הקב\"ה", "תנא", "דבי", "ר'", "ישמעאל", "(בראשית", "א,", "א)", "בראשית", "אל", "תיקרי", "בראשית", "אלא", "ברא", "שית"]
def paragraph3 : List String := ["תניא", "ר'", "יוסי", "אומר", "שיתין", "מחוללין", "ויורדין", "עד", "תהום", "שנאמר", "(ישעיהו", "ה,", "א)", "אשירה", "נא", "לידידי", "שירת", "דודי", "לכרמו", "כרם", "היה", "לידידי", "בקרן", "בן", "שמן", "ויעזקהו", "ויסקלהו", "ויטעהו", "שורק", "ויבן", "מגדל", "בתוכו", "וגם", "יקב", "חצב", "בו", "ויטעהו", "שורק", "זה", "בית", "המקדש", "ויבן", "מגדל", "בתוכו", "זה", "מזבח", "וגם", "יקב", "חצב", "בו", "אלו", "השיתין"]
def paragraph4 : List String := ["תניא", "א\"ר", "אלעזר", "בר", "צדוק", "לול", "קטן", "היה", "בין", "כבש", "למזבח", "במערבו", "של", "כבש", "ואחת", "לשבעים", "שנה", "פרחי", "כהונה", "יורדין", "לשם", "ומלקטין", "משם", "יין", "קרוש", "שדומה", "לעיגולי", "דבילה", "ובאין", "ושורפין", "אותו", "בקדושה", "שנא'", "(במדבר", "כח,", "ז)", "בקדש", "הסך", "נסך", "שכר", "לה'"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev descendToDepths (hollow yoseView : Bool) : Bool := hollow && yoseView
abbrev descentsIn (years : Nat) : Nat := years / 70

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 58).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (h y : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 61).take 5 = ["שיתין", "מחוללין", "ויורדין", "עד", "תהום"]) ∧
    (descendToDepths h y = true ↔ h = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

theorem consequence (y : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 123).take 7 = ["ואחת", "לשבעים", "שנה", "פרחי", "כהונה", "יורדין", "לשם"]) ∧
    (y = 140 → descentsIn y = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.DrainpipesFromCreationToTheDepths
