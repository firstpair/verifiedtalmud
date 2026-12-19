import VerifiedTalmud.Catalog
/-! 89b:1, 89b:2. Under the passage’s assumption of certain waiver, the injured outsider receives a claim whose entire realizable value is lost. No recovery is improved by the court’s effort. The husband as debtor loses no payment if the claim is forgiven. Rabbi Meir’s rule still bars leaving the wife without marriage-contract protection, a distinct condition. -/
namespace Talmud.TwoBuyersOfASettlement
open Catalog

def paragraph1 : List String := ["דאי", "מחלה", "לגבי", "בעל", "לא", "קא", "מפסיד", "דהשתא", "נמי", "לא", "מידי", "קא", "יהבה", "ליה", "סוף", "סוף", "כל", "לגבי", "בעל", "ודאי", "מחלה", "ואטרוחי", "בי", "דינא", "בכדי", "לא", "מטרחינן"]
def paragraph2 : List String := ["אלא", "הא", "דתניא", "וכן", "היא", "שחבלה", "בבעלה", "לא", "הפסידה", "כתובתה", "אמאי", "תזבנינה", "ניהליה", "לכתובתה", "לבעלה", "בטובת", "הנאה", "בהא", "חבלה", "דאי", "מחלה", "לגבי", "בעל", "ליכא", "פסידא"]

def words : List String := paragraph1 ++ paragraph2
def context89ap14 : List String := ["וכי", "תימא", "זבינא", "ניהליה", "לההוא", "דחבלה", "ביה", "בטובת", "הנאה"]
def context89bp3 : List String := ["הא", "ודאי", "ר\"מ", "היא", "דאמר", "אסור", "לאדם", "שישהא", "את", "אשתו", "אפילו", "שעה", "אחת", "בלא", "כתובה"]
def loss (husband waiver : Bool) (value : Nat) := if waiver && !husband then value else 0
def permitted (debtSurvives protectedOtherwise : Bool) := debtSurvives || protectedOtherwise
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context89bp3.drop 0).take 4 = ["הא", "ודאי", "ר\"מ", "היא"]) else
  false

theorem thirdParty (v : Nat) :
    ((words.drop 21).take 6 = ["ואטרוחי", "בי", "דינא", "בכדי", "לא", "מטרחינן"]) ∧
    (((context89ap14.drop 4).take 5 = ["לההוא", "דחבלה", "ביה", "בטובת", "הנאה"]) ∧ (v - loss false true v = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [loss]

theorem husband (v : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 38).take 4 = ["תזבנינה", "ניהליה", "לכתובתה", "לבעלה"]) ∧
    (((context89bp3.drop 10).take 5 = ["אפילו", "שעה", "אחת", "בלא", "כתובה"]) ∧ (loss true true v = 0 ∧ permitted false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

end Talmud.TwoBuyersOfASettlement
