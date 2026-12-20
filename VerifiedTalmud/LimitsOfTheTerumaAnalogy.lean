import VerifiedTalmud.Catalog
/-! 18b:1–3, 18b:4–6, 18b:7, 18b:12. The preceding analogy suggests diversion. In a case of ordinary wear compare a disjunctive test with a conjunctive one, holding detachment and the attribution of an agent’s act fixed. Use numerical identifiers for the two actors, objects and occasions. Assume a detached item, attribute an authorized act to its principal, and test a damaging use. Failure of any one identity then defeats the proposed conjunction. Compare the ordinary wear rule with benefit from an item that incurs no impairment through that use. The extension matters only where there is benefit without damage. Use the continuation’s case of spending sacred funds for another sacred purpose. Compare the narrowing condition with diversion alone, leaving the disputed time of liability to the next discussion. -/
namespace Talmud.LimitsOfTheTerumaAnalogy
open Catalog

def paragraph1 : List String := ["אבותיהם", "ויזנו", "אחרי", "הבעלים"]
def paragraph2 : List String := ["יכול", "פגם", "ולא", "נהנה", "או", "נהנה", "ולא", "פגם"]
def paragraph3 : List String := ["ובמחובר", "לקרקע", "ובשליח", "שעשה", "שליחותו"]
def paragraph4 : List String := ["תלמוד", "לומר", "וחטאה", "נאמר", "(ויקרא", "כב", "ט)", "חטא", "בתרומה", "ונאמר", "חטא", "במעילה"]
def paragraph5 : List String := ["מה", "חטא", "האמור", "בתרומה", "פוגם", "ונהנה", "ומי", "שפגם", "נהנה", "ובדבר", "שפוגם", "בו", "נהנה", "ופגימתו", "והנאתו", "כאחד", "ובתלוש", "מן", "הקרקע", "ובשליח", "שעשה", "שליחותו"]
def paragraph6 : List String := ["אף", "חטא", "האמור", "במעילה", "פוגם", "ונהנה", "ומי", "שפגם", "נהנה", "ובדבר", "שפוגם", "בו", "נהנה", "ופגימתו", "והנאתו", "כאחד", "ובתלוש", "מן", "הקרקע", "ובשליח", "שעשה", "שליחותו"]
def paragraph7 : List String := ["אין", "לי", "אלא", "אוכל", "ונהנה", "בדבר", "שאין", "בו", "פגם", "מנין"]
def paragraph12 : List String := ["אי", "מה", "חטא", "האמור", "בתרומה"]
def context18ap14 : List String := ["(ויקרא", "ה,", "טו)", "כי", "תמעל", "מעל", "אין", "מעל", "אלא", "שנוי", "וכן", "הוא", "אומר", "(במדבר", "ה,", "יב)", "איש", "איש", "כי", "תשטה", "אשתו", "ומעלה", "בו", "מעל", "ואומר", "(דברי", "הימים", "א", "ה,", "כה)", "וימעלו", "באלהי"]
def context18bp9 : List String := ["ת\"ל", "(ויקרא", "ה,", "טו)", "תמעול", "מעל", "מ\"מ"]
def context19ap1 : List String := ["עד", "שיצא", "מן", "הקדש", "לחול"]
def context19ap2 : List String := ["מן", "הקדש", "לקדש", "כגון", "לקח", "קיני", "זבים", "וקיני", "זבות", "וקיני", "יולדות"]
def context19ap3 : List String := ["ושקל", "שקלו", "והביא", "חטאתו", "ואשמו", "מן", "ההקדש", "כיון", "שהוציא", "מעל", "דברי", "ר'", "שמעון", "רבי", "יהודה", "אומר", "עד", "שיזרוק", "הדם", "מנין", "ת\"ל", "(ויקרא", "ה,", "טו)", "תמעול", "מעל", "מכל", "מקום"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph12

def damageCase (damage benefit : Bool) (actor item instant : Nat × Nat) :=
  damage = true ∧ benefit = true ∧ actor.1 = actor.2 ∧ item.1 = item.2 ∧ instant.1 = instant.2
def permitTest (wear benefit damage : Bool) := benefit && (!wear || damage)
def transfer (diverted ordinaryUse : Bool) := diverted && ordinaryUse

theorem candidate (d b : Bool) :
    ((context18ap14.drop 6).take 4 = ["אין", "מעל", "אלא", "שנוי"] ∧
     (words.drop 0).take 4 = ["אבותיהם", "ויזנו", "אחרי", "הבעלים"] ∧
     (words.drop 4).take 8 = ["יכול", "פגם", "ולא", "נהנה", "או", "נהנה", "ולא", "פגם"] ∧
     (words.drop 12).take 5 = ["ובמחובר", "לקרקע", "ובשליח", "שעשה", "שליחותו"]) ∧
    ((d || b) ≠ permitTest true b d ↔ d ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem alignedEvents (a b i j u v : Nat) :
    ((words.drop 26).take 3 = ["ונאמר", "חטא", "במעילה"] ∧
     (words.drop 35).take 7 = ["ומי", "שפגם", "נהנה", "ובדבר", "שפוגם", "בו", "נהנה"] ∧
     (words.drop 64).take 9 = ["ופגימתו", "והנאתו", "כאחד", "ובתלוש", "מן", "הקרקע", "ובשליח", "שעשה", "שליחותו"]) ∧
    (¬ damageCase true true (a,b) (i,j) (u,v) ↔ a ≠ b ∨ i ≠ j ∨ u ≠ v) := by
  refine ⟨by decide, ?_⟩
  simp [damageCase] <;> omega

theorem noWear (b d : Bool) :
    ((context18bp9.drop 4).take 3 = ["תמעול", "מעל", "מ\"מ"] ∧
     (words.drop 78).take 5 = ["בדבר", "שאין", "בו", "פגם", "מנין"]) ∧
    (permitTest true b d ≠ permitTest false b d ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem otherSacredPurpose (d o : Bool) :
    ((context19ap1.drop 0).take 5 = ["עד", "שיצא", "מן", "הקדש", "לחול"] ∧
     (context19ap2.drop 0).take 3 = ["מן", "הקדש", "לקדש"] ∧
     (context19ap3.drop 7).take 3 = ["כיון", "שהוציא", "מעל"] ∧
     (words.drop 83).take 5 = ["אי", "מה", "חטא", "האמור", "בתרומה"]) ∧
    (transfer d o ≠ d ↔ d = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.LimitsOfTheTerumaAnalogy
