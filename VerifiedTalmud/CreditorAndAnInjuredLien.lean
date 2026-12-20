import VerifiedTalmud.Catalog
/-! 33b:11–13, 33b:20, 33b:23–24. Compare the baraita’s initial descriptions of collection and sale. For an innocuous ox the owner alone can transfer before judgment, subject to the victim’s claim. A forewarned ox is ordinary property. Rav Sheizevi identifies depreciation after slaughter. Rav Huna son of Rav Yehoshua extends exemption for damaging a lien beyond the argument that only the animal’s breath was taken. Compare chronological priority with the answer based on the injuring body. This special right follows the ox even after collection, so the example cannot settle the general rule for later creditors. -/
namespace Talmud.CreditorAndAnInjuredLien
open Catalog

def paragraph11 : List String := ["ת\"ר", "שור", "תם", "שהזיק", "עד", "שלא", "עמד", "בדין", "מכרו", "מכור", "הקדישו", "מוקדש", "שחטו", "ונתנו", "במתנה", "מה", "שעשה", "עשוי", "משעמד", "בדין", "מכרו", "אינו", "מכור", "הקדישו", "אינו", "מוקדש", "שחטו", "ונתנו", "במתנה", "לא", "עשה", "ולא", "כלום"]
def paragraph12 : List String := ["קדמו", "בעלי", "חובות", "והגביהו", "בין", "חב", "עד", "שלא", "הזיק", "בין", "הזיק", "עד", "שלא", "חב", "לא", "עשו", "ולא", "כלום", "לפי", "שאין", "משתלם", "אלא", "מגופו"]
def paragraph13 : List String := ["מועד", "שהזיק", "בין", "שעמד", "בדין", "בין", "שלא", "עמד", "בדין", "מכרו", "מכור", "הקדישו", "מוקדש", "שחטו", "ונתנו", "במתנה", "מה", "שעשה", "עשוי", "קדמו", "בעלי", "חובות", "והגביהו", "בין", "חב", "עד", "שלא", "הזיק", "בין", "הזיק", "עד", "שלא", "חב", "מה", "שעשה", "עשוי", "לפי", "שאין", "משתלם", "אלא", "מן", "העלייה:"]
def paragraph20 : List String := ["פשיטא", "מהו", "דתימא", "התם", "הוא", "דא\"ל", "לא", "חסרתיך", "ולא", "מידי", "דא\"ל", "זיקא", "בעלמא", "הוא", "דשקלי", "מינך", "אבל", "בעלמא", "ליחייב", "קמ\"ל"]
def paragraph23 : List String := ["קדמו", "בעלי", "חובות", "והגביהו", "בין", "חב", "עד", "שלא", "הזיק", "בין", "הזיק", "עד", "שלא", "חב", "לא", "עשה", "ולא", "כלום", "לפי", "שאין", "משלם", "אלא", "מגופו"]
def paragraph24 : List String := ["בשלמא", "הזיק", "עד", "שלא", "חב", "ניזקין", "קדמו", "אבל", "חב", "עד", "שלא", "הזיק", "ב\"ח", "קדים"]
def context33bp18 : List String := ["אמר", "רב", "שיזבי", "לא", "נצרכא", "אלא", "לפחת", "שחיטה"]
def context33bp19 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "זאת", "אומרת", "המזיק", "שעבודו", "של", "חבירו", "פטור"]
def context34ap1 : List String := ["ואפילו", "הזיק", "עד", "שלא", "חב", "בעל", "חוב", "קדים", "ש\"מ", "ב\"ח", "מאוחר", "שקדם", "וגבה", "מה", "שגבה", "לא", "גבה"]
def context34ap2 : List String := ["לא", "לעולם", "אימא", "לך", "מה", "שגבה", "גבה", "ושאני", "התם", "דא\"ל", "אילו", "גבך", "הוה", "לא", "מינך", "הוה", "גבי", "ליה", "דהאי", "תורא", "דאזקן", "מיניה", "משתלמנא:"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph20 ++ paragraph23 ++ paragraph24

def effective (warned trial creditor : Bool) := warned || (!trial && !creditor)
def lienExempt (generalRule onlyBreath : Bool) := generalRule || onlyBreath
def firstClaim (againstBody olderDebt : Bool) := !againstBody && olderDebt

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((context33bp18.drop 0).take 3 = ["אמר", "רב", "שיזבי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context33bp19.drop 0).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem alienation (warned tried : Bool) :
    ((words.drop 18).take 5 = ["משעמד", "בדין", "מכרו", "אינו", "מכור"] ∧
     (words.drop 47).take 9 = ["לא", "עשו", "ולא", "כלום", "לפי", "שאין", "משתלם", "אלא", "מגופו"] ∧
     (words.drop 89).take 9 = ["מה", "שעשה", "עשוי", "לפי", "שאין", "משתלם", "אלא", "מן", "העלייה:"]) ∧
    ((effective warned tried false ≠ effective warned tried true ↔ warned = false ∧ tried = false) ∧ (effective warned tried true = true ↔ warned = true)) := by
  refine ⟨by decide, ?_⟩
  cases warned <;> cases tried <;> decide

theorem loss (breath : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 109).take 9 = ["זיקא", "בעלמא", "הוא", "דשקלי", "מינך", "אבל", "בעלמא", "ליחייב", "קמ\"ל"]) ∧
    (lienExempt true breath = true ∧ (lienExempt true breath ≠ lienExempt false breath ↔ breath = false)) := by
  refine ⟨by decide, ?_⟩
  cases breath <;> decide

theorem chronology (older : Bool) :
    ((context34ap1.drop 9).take 4 = ["ב\"ח", "מאוחר", "שקדם", "וגבה"] ∧
     (context34ap2.drop 18).take 5 = ["דהאי", "תורא", "דאזקן", "מיניה", "משתלמנא:"] ∧
     (words.drop 132).take 9 = ["לא", "עשה", "ולא", "כלום", "לפי", "שאין", "משלם", "אלא", "מגופו"] ∧
     (words.drop 148).take 7 = ["אבל", "חב", "עד", "שלא", "הזיק", "ב\"ח", "קדים"]) ∧
    (firstClaim true older = false ∧ (firstClaim false older ≠ firstClaim true older ↔ older = true)) := by
  refine ⟨by decide, ?_⟩
  cases older <;> decide

end Talmud.CreditorAndAnInjuredLien
