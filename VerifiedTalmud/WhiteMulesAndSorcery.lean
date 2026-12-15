import VerifiedTalmud.Catalog
/-! 7b:13–14. The flags mark a white mule and white tops of its legs. Only a wound from a mule whose legs are white at the top does not heal. Rabbi Yehoshua ben Levi explains the name yemim from the terror they cast. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. The flags mark sorcery that is cast and great merit. Rabbi Ḥanina is different because his merit is great; against others sorcery works. -/
namespace Talmud.WhiteMulesAndSorcery
open Catalog

def paragraph13 : List String := ["אמר", "ר'", "יהושע", "בן", "לוי", "למה", "נקרא", "שמן", "ימים", "שאימתם", "מוטלת", "על", "הבריות", "דאמר", "ר'", "חנינא", "מימי", "לא", "שאלני", "אדם", "על", "מכת", "פרדה", "לבנה", "וחיה", "והא", "קחזינא", "דחיי", "אימא", "וחיית", "והא", "קחזינא", "דמיתסי", "דחיוורן", "ריש", "כרעייהו", "קא", "אמרינן"]
def paragraph14 : List String := ["(דברים", "ד,", "לה)", "אין", "עוד", "מלבדו", "אמר", "רבי", "חנינא", "ואפילו", "כשפים", "ההיא", "איתתא", "דהות", "קא", "מהדרא", "למישקל", "עפרא", "מתותיה", "כרעיה", "דרבי", "חנינא", "אמר", "לה", "שקולי", "לא", "מסתייעא", "מילתיך", "אין", "עוד", "מלבדו", "כתיב", "והאמר", "ר'", "יוחנן", "למה", "נקרא", "שמן", "כשפים", "שמכחישין", "פמליא", "של", "מעלה", "שאני", "ר'", "חנינא", "דנפישא", "זכותיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev woundHeals (whiteMule whiteLegs : Bool) : Bool := !(whiteMule && whiteLegs)
abbrev sorceryWorks (cast greatMerit : Bool) : Bool := cast && !greatMerit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 14).take 2 = ["ר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 71).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 5 = ["דחיוורן", "ריש", "כרעייהו", "קא", "אמרינן"]) ∧
    (woundHeals true true = false ∧ woundHeals false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 81).take 5 = ["שאני", "ר'", "חנינא", "דנפישא", "זכותיה"]) ∧
    (sorceryWorks true true = false ∧ sorceryWorks true false = true ∧ sorceryWorks false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhiteMulesAndSorcery
