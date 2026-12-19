import VerifiedTalmud.Catalog
/-! 27b:17. Rabba requires the full blast within the obligation. With direct sound throughout, a daytime end cannot compensate for a pre-dawn beginning. Answer Abaye with the later case of the blower emerging while sounding for himself. Neither location is intrinsically disqualified. With the time fixed, both parts must still be heard clearly. -/
namespace Talmud.AChangeOfPlaceOrADawnBoundary
open Catalog

def words : List String := ["אמר", "רבה"]

def context27bp17 : List String := ["אמר", "רבה"]
def context28ap2 : List String := ["אמר", "ליה", "אביי", "מאי", "שנא", "התם", "דבעינא", "כולה", "תקיעה", "בחיובא", "וליכא", "הכא", "נמי", "בעינא", "כולה", "תקיעה", "בחיובא", "וליכא"]
def context28ap1 : List String := ["שמע", "מקצת", "תקיעה", "בבור", "ומקצת", "תקיעה", "על", "שפת", "הבור", "יצא", "מקצת", "תקיעה", "קודם", "שיעלה", "עמוד", "השחר", "ומקצת", "תקיעה", "לאחר", "שיעלה", "עמוד", "השחר", "לא", "יצא"]
def context28ap3 : List String := ["הכי", "השתא", "התם", "לילה", "לאו", "זמן", "חיובא", "הוא", "כלל", "הכא", "בור", "מקום", "חיובא", "הוא", "לאותן", "העומדין", "בבור"]
def context28ap7 : List String := ["כי", "קאמר", "רבה", "בתוקע", "ועולה", "לנפשיה"]
def whole (start dawn : Nat) (clearFirst clearLast : Bool) :=
  dawn ≤ start ∧ clearFirst = true ∧ clearLast = true
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context27bp17.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((context28ap2.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (s dawn e : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבה"]) ∧
    (((context28ap1.drop 0).take 10 = ["שמע", "מקצת", "תקיעה", "בבור", "ומקצת", "תקיעה", "על", "שפת", "הבור", "יצא"] ∧ (context28ap1.drop 10).take 14 = ["מקצת", "תקיעה", "קודם", "שיעלה", "עמוד", "השחר", "ומקצת", "תקיעה", "לאחר", "שיעלה", "עמוד", "השחר", "לא", "יצא"] ∧ (context28ap3.drop 3).take 6 = ["לילה", "לאו", "זמן", "חיובא", "הוא", "כלל"]) ∧ (s < dawn → dawn < e → ¬ whole s dawn true true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [whole]
  <;> omega

theorem consequence (s d : Nat) (first last : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבה"]) ∧
    (((context28ap1.drop 0).take 10 = ["שמע", "מקצת", "תקיעה", "בבור", "ומקצת", "תקיעה", "על", "שפת", "הבור", "יצא"] ∧ (context28ap1.drop 10).take 14 = ["מקצת", "תקיעה", "קודם", "שיעלה", "עמוד", "השחר", "ומקצת", "תקיעה", "לאחר", "שיעלה", "עמוד", "השחר", "לא", "יצא"] ∧ (context28ap7.drop 3).take 3 = ["בתוקע", "ועולה", "לנפשיה"]) ∧ (d ≤ s → (whole s d first last ↔ first = true ∧ last = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro time
  simp [whole, time]

end Talmud.AChangeOfPlaceOrADawnBoundary
