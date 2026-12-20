import VerifiedTalmud.Catalog
/-! 15a:6, 15a:21. Compare the statutory fines, without adding other compensation to either one. The fine for defamation is twice as large. Rava connects that fine to the bad name, and the mishnah also adduces the wilderness decree. Going out and leaving over are separately cited on 15b. With the other five groups held at Rabbi Yehuda’s figures, ten requires exactly two manna incidents. -/
namespace Talmud.TheFineAndTheMannaTrials
open Catalog

def paragraph6 : List String := ["נמצא", "האומר", "בפיו", "חמור", "מן", "העושה", "מעשה", "שכן", "מצינו", "שלא", "נתחתם", "גזר", "דין", "על", "אבותינו", "במדבר", "אלא", "על", "לשון", "הרע", "שנאמר", "(במדבר", "יד,", "כב)", "וינסו", "אותי", "זה", "עשר", "פעמים", "וגו':"]
def paragraph21 : List String := ["שנים", "במן", "דכתיב"]
def context15ap8 : List String := ["אמר", "רבא", "אמר", "קרא", "(דברים", "כב,", "יט)", "כי", "הוציא", "שם", "רע", "על", "שם", "רע", "שהוציא:"]
def context15ap14 : List String := ["תניא", "אמר", "ר'", "יהודה", "עשר", "נסיונות", "ניסו", "אבותינו", "להקב\"ה", "שנים", "בים", "ושנים", "במים", "שנים", "במן", "שנים", "בשליו", "אחת", "בעגל", "ואחת", "במדבר", "פארן"]
def context15ap4 : List String := ["רבא", "אמר", "דאמר", "קרא", "(דברים", "כב,", "כט)", "ונתן", "האיש", "השוכב", "עמה", "וגו'", "הנאת", "שכיבה", "חמשים", "מכלל", "דאיכא", "מילתא", "אחריתי", "ומאי", "ניהו", "בושת", "ופגם:"]
def context15ap5 : List String := ["מתני׳", "במוציא", "שם", "רע", "להקל", "ולהחמיר", "כיצד", "אחד", "שהוציא", "שם", "רע", "על", "גדולה", "שבכהונה", "ועל", "קטנה", "שבישראל", "נותן", "מאה", "סלע"]
def context15bp1 : List String := ["{שמות", "טז", "}", "אל", "תצאו", "ויצאו", "אל", "תותירו", "ויותירו"]
def words : List String := paragraph6 ++ paragraph21

def trials (manna : Nat) := 2+2+manna+2+1+1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context15ap8.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context15ap14.drop 3).take 3 = ["יהודה", "עשר", "נסיונות"]) else
  false

theorem fine (speech act : Nat) :
    (inPassage «rava» = true ∧
     (context15ap4.drop 12).take 3 = ["הנאת", "שכיבה", "חמשים"] ∧
     (context15ap5.drop 17).take 3 = ["נותן", "מאה", "סלע"] ∧
     (words.drop 0).take 7 = ["נמצא", "האומר", "בפיו", "חמור", "מן", "העושה", "מעשה"] ∧
     (words.drop 16).take 4 = ["אלא", "על", "לשון", "הרע"]) ∧
    (speech = 100 → act = 50 → speech = 2*act ∧ act < speech) := by
  refine ⟨by decide, ?_⟩
  omega

theorem manna (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context15bp1.drop 3).take 6 = ["אל", "תצאו", "ויצאו", "אל", "תותירו", "ויותירו"] ∧
     (words.drop 30).take 3 = ["שנים", "במן", "דכתיב"]) ∧
    (trials n = 10 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold trials
  omega

end Talmud.TheFineAndTheMannaTrials
