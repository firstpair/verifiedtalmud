import VerifiedTalmud.Catalog
/-! 41a:7–11. Rav Pappa and Rav Huna son of Rav Yehoshua disagree on the classification. For a collectible loss of twice h, any later decline in the carcass falls on its owner in either ox case. After the amount and collection rules, track possible omitted distinctions in payment upon admission and proportional ransom. Under Rabbi Yosei HaGelili at 41b:1 the second proposed omission disappears, leaving the first dependent on classification. -/
namespace Talmud.HalfDamagesAndAnIncompleteList
open Catalog

def paragraph7 : List String := ["סימן", "היזיק", "מה", "והמית", "כלל:", "תנן", "הניזק", "והמזיק", "בתשלומין", "בשלמא", "למאן", "דאמר", "פלגא", "ניזקא", "ממונא", "היינו", "דשייך", "ניזק", "בתשלומין", "אלא", "למ\"ד", "פלגא", "ניזקא", "קנסא", "השתא", "דלאו", "דידיה", "קא", "שקיל", "בתשלומין", "איתיה"]
def paragraph8 : List String := ["לא", "נצרכא", "אלא", "לפחת", "נבילה", "פחת", "נבילה", "תנינא", "תשלומי", "נזק", "מלמד", "שהבעלים", "מטפלין", "בנבילה"]
def paragraph9 : List String := ["חדא", "בתם", "וחדא", "במועד", "וצריכא", "דאי", "אשמועינן", "תם", "משום", "דאכתי", "לא", "איעד", "אבל", "מועד", "דאיעד", "אימא", "לא", "ואי", "אשמועינן", "מועד", "משום", "דקא", "משלם", "כוליה", "אבל", "תם", "אימא", "לא", "צריכא"]
def paragraph10 : List String := ["ת\"ש", "מה", "בין", "תם", "למועד", "שהתם", "משלם", "חצי", "נזק", "מגופו", "ומועד", "משלם", "נזק", "שלם", "מן", "העלייה", "ולא", "קתני", "שהתם", "אינו", "משלם", "ע\"פ", "עצמו", "ומועד", "משלם", "ע\"פ", "עצמו"]
def paragraph11 : List String := ["תנא", "ושייר", "מאי", "שייר", "דהאי", "שייר", "שייר", "חצי", "כופר", "אי", "משום", "חצי", "כופר", "לאו", "שיורא", "הוא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context41ap5 : List String := ["האומר", "גנבתי", "משלם", "את", "הקרן", "וכו':", "איתמר", "פלגא", "ניזקא", "רב", "פפא", "אמר", "פלגא", "ניזקא", "ממונא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "פלגא", "ניזקא", "קנסא"]
def context41bp1 : List String := ["הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "תם", "משלם", "חצי", "כופר"]
def victimLoss (full : Bool) (half decline : Nat) :=
  2*half - (if full then 2*half else half) + decline
def omitted (fine halfRansom : Bool) := (fine, !halfRansom)
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context41ap5.drop 9).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context41ap5.drop 15).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-yose-hagelili» then decide ((context41bp1.drop 2).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (full : Bool) (h decline : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 3 = ["הניזק", "והמזיק", "בתשלומין"] ∧
     (words.drop 12).take 3 = ["פלגא", "ניזקא", "ממונא"] ∧
     (words.drop 21).take 3 = ["פלגא", "ניזקא", "קנסא"] ∧
     (words.drop 34).take 2 = ["לפחת", "נבילה"] ∧
     (words.drop 45).take 4 = ["חדא", "בתם", "וחדא", "במועד"]) ∧
    (victimLoss full h decline = victimLoss full h 0 + decline ∧ victimLoss true h decline = decline) := by
  refine ⟨by decide, ?_⟩
  cases full <;> simp [victimLoss]

theorem consequence (fine : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 79).take 11 = ["שהתם", "משלם", "חצי", "נזק", "מגופו", "ומועד", "משלם", "נזק", "שלם", "מן", "העלייה"] ∧
     (words.drop 90).take 7 = ["ולא", "קתני", "שהתם", "אינו", "משלם", "ע\"פ", "עצמו"] ∧
     (words.drop 107).take 3 = ["שייר", "חצי", "כופר"] ∧
     (words.drop 114).take 3 = ["לאו", "שיורא", "הוא"]) ∧
    (((context41bp1.drop 7).take 4 = ["תם", "משלם", "חצי", "כופר"]) ∧ (omitted fine true = (true,false) ↔ fine = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases fine <;> decide

end Talmud.HalfDamagesAndAnIncompleteList
