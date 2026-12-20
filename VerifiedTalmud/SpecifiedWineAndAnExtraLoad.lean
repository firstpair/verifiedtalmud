import VerifiedTalmud.Catalog
/-! 79b:1, 79b:3–4, 79b:5, 79b:9. Assume loss of both boat and wine. A generic promise permits substitution. Rav Pappa confines Rabbi Natan’s status quo rule to two specified objects and distinguishes two generic promises. For the half-fare plus mere complaint reading, no replacement customer would raise a claim for lost rent, while actual wear would support damages. Model the necessary conditions for only a nonmonetary grievance. Assume a constant extra rate per unit of travel. The added load travels the second half alone. Objections about changed plans or extra rope are recorded independently of that distance charge. Model the historical hiring categories as given, including Rav Pappa’s combined pregnancy and nursing example within the permitted female category. No general physical assumption is needed. -/
namespace Talmud.SpecifiedWineAndAnExtraLoad
open Catalog

def paragraph1 : List String := ["נימא", "ליה", "הב", "לי", "ההוא", "חמרא", "ואנא", "מייתינא", "ספינתא"]
def paragraph3 : List String := ["ת\"ר", "השוכר", "את", "הספינה", "ופרקה", "לה", "בחצי", "הדרך", "נותן", "לו", "שכרו", "של", "חצי", "הדרך", "ואין", "לו", "עליו", "אלא", "תרעומת", "היכי", "דמי", "אילימא", "דקא", "משכח", "לאגורה", "אמאי", "אית", "ליה", "תרעומת", "ואי", "דלא", "קא", "משכח", "לאגורה", "כוליה", "אגרה", "בעי", "שלומי"]
def paragraph4 : List String := ["לעולם", "דקא", "משכח", "לאגורה", "אלא", "אמאי", "אית", "ליה", "תרעומת", "משום", "רפסתא", "דספינתא", "אי", "הכי", "טענתא", "מעלייתא", "הוא", "וממונא", "אית", "ליה", "גביה"]
def paragraph5 : List String := ["אלא", "מאי", "פרקה", "דפרקה", "לטועניה", "בגויה", "אלא", "מאי", "תרעומת", "משום", "שינוי", "דעתא", "אי", "נמי", "לאשלא", "יתירא"]
def paragraph9 : List String := ["ת\"ר", "השוכר", "את", "החמור", "לרכוב", "עליה", "איש", "לא", "תרכב", "עליה", "אשה", "אשה", "רוכב", "עליה", "איש", "ואשה", "בין", "גדולה", "ובין", "קטנה", "אפילו", "מעוברת", "ואפילו", "מניקה"]
def context79ap15 : List String := ["ת\"ר", "השוכר", "את", "הספינה", "וטבעה", "לה", "בחצי", "הדרך", "ר'", "נתן", "אומר", "אם", "נתן", "לא", "יטול", "ואם", "לא", "נתן", "לא", "יתן"]
def context79ap16 : List String := ["היכי", "דמי", "אילימא", "בספינה", "זו", "ויין", "סתם", "אם", "נתן", "אמאי", "לא", "יטול", "נימא", "ליה", "הב", "לי", "ספינתא", "דאנא", "מייתינא", "חמרא", "אלא", "בספינה", "סתם", "ויין", "זה", "אם", "לא", "נתן", "אמאי", "לא", "יתן"]
def context79bp2 : List String := ["אמר", "רב", "פפא", "לא", "משכחת", "לה", "אלא", "בספינה", "זו", "ויין", "זה", "אבל", "בספינה", "סתם", "ויין", "סתם", "חולקין"]
def context79bp10 : List String := ["השתא", "מניקה", "אמרת", "מעוברת", "מיבעיא", "אמר", "רב", "פפא", "מעוברת", "והיא", "מניקה", "קאמר"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9

def canReplace (specified : Bool) := !specified
def complaintOnly (relet loss : Bool) := relet && !loss
def additional (rate distance : Nat) := rate * distance
def passenger (hiredForWoman isWoman : Bool) := hiredForWoman || !isWoman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context79ap15.drop 8).take 3 = ["ר'", "נתן", "אומר"]) else
  if p = «rav-pappa» then decide ((context79bp2.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem particular (boat wine : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-pappa» = true ∧
     (context79ap16.drop 21).take 4 = ["בספינה", "סתם", "ויין", "זה"] ∧
     (words.drop 2).take 7 = ["הב", "לי", "ההוא", "חמרא", "ואנא", "מייתינא", "ספינתא"]) ∧
    ((canReplace boat = true ∧ canReplace wine = false) ↔ boat = false ∧ wine = true) := by
  refine ⟨by decide, ?_⟩
  cases boat <;> cases wine <;> decide

theorem reletting (relet wear : Bool) :
    ((words.drop 38).take 9 = ["ואי", "דלא", "קא", "משכח", "לאגורה", "כוליה", "אגרה", "בעי", "שלומי"] ∧
     (words.drop 61).take 7 = ["טענתא", "מעלייתא", "הוא", "וממונא", "אית", "ליה", "גביה"]) ∧
    (complaintOnly relet wear = true ↔ relet = true ∧ wear = false) := by
  refine ⟨by decide, ?_⟩
  cases relet <;> cases wear <;> decide

theorem cargo (rate half : Nat) :
    ((words.drop 71).take 3 = ["דפרקה", "לטועניה", "בגויה"] ∧
     (words.drop 77).take 7 = ["משום", "שינוי", "דעתא", "אי", "נמי", "לאשלא", "יתירא"]) ∧
    (additional rate (half+half) = additional rate half + additional rate half) := by
  refine ⟨by decide, ?_⟩
  simp [additional, Nat.mul_add]

theorem rider (rider : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context79bp10.drop 8).take 4 = ["מעוברת", "והיא", "מניקה", "קאמר"] ∧
     (words.drop 90).take 5 = ["איש", "לא", "תרכב", "עליה", "אשה"] ∧
     (words.drop 104).take 4 = ["אפילו", "מעוברת", "ואפילו", "מניקה"]) ∧
    (passenger true rider = true ∧ (passenger false rider ≠ passenger true rider ↔ rider = true)) := by
  refine ⟨by decide, ?_⟩
  cases rider <;> decide

end Talmud.SpecifiedWineAndAnExtraLoad
