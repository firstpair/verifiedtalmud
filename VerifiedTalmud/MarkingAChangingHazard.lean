import VerifiedTalmud.Catalog
/-! 5b:4, 5b:19–20. Use Rav Pappa’s exact olive measure. A positive threshold is met now but any loss takes the material below it. This establishes a possible mismatch with a lasting marker. Use Ulla’s placement in one dimension. Assume the grave lies inside the field and no burial in the public way. With the outer trees at the limits no admissible grave is beyond them. Moving the left tree inward loses the endpoint. -/
namespace Talmud.MarkingAChangingHazard
open Catalog

def paragraph4 : List String := ["וכזית", "מן", "המת", "אינו", "מטמא", "באהל", "והא", "(תניא)", "אלו", "שמטמאין", "באהל", "כזית", "מן", "המת"]
def paragraph19 : List String := ["וליחוש", "דלמא", "אילנות", "מגואי", "וקבר", "מבראי"]
def paragraph20 : List String := ["כדאמר", "עולא", "בעומדין", "על", "הגבולין", "הכא", "נמי", "בעומדין", "על", "הגבולין"]
def context5bp5 : List String := ["אמר", "רב", "פפא", "הכא", "בכזית", "מצומצם", "עסקינן", "דסוף", "סוף", "מיחסר", "חסר", "מוטב", "ישרפו", "עליו", "תרומה", "וקדשים", "לפי", "שעה", "ואל", "ישרפו", "עליו", "לעולם"]
def context5bp2 : List String := ["תנו", "רבנן", "אין", "מציינין", "לא", "על", "כזית", "מן", "המת", "ולא", "על", "עצם", "כשעורה", "ולא", "על", "דבר", "שאינו", "מטמא", "באהל", "אבל", "מציינין", "על", "השדרה", "ועל", "הגולגולת", "על", "רוב", "בנין", "ועל", "רוב", "מנין", "המת"]
def context5bp18 : List String := ["אמר", "רב", "פפא", "כי", "תניא", "ההיא", "בשדה", "שאבד", "בה", "קבר", "דציינוה", "יש", "בה", "אילנות", "בידוע", "שנחרש", "בה", "קבר", "אין", "בה", "אילנות", "בידוע", "שאבד", "בה", "קבר"]
def words : List String := paragraph4 ++ paragraph19 ++ paragraph20

def persists (amount loss threshold : Nat) := threshold ≤ amount - loss
def interior (start stop point : Nat) := start ≤ point ∧ point ≤ stop

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context5bp5.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «ulla» then decide ((words.drop 20).take 2 = ["כדאמר", "עולא"]) else
  false

theorem exactMinimum (z loss : Nat) :
    (inPassage «rav-pappa» = true ∧
     (context5bp5.drop 3).take 4 = ["הכא", "בכזית", "מצומצם", "עסקינן"] ∧
     (context5bp2.drop 2).take 7 = ["אין", "מציינין", "לא", "על", "כזית", "מן", "המת"] ∧
     (words.drop 8).take 6 = ["אלו", "שמטמאין", "באהל", "כזית", "מן", "המת"]) ∧
    (0 < z → persists z 0 z ∧ (persists z loss z ↔ loss = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold persists
  omega

theorem borders (a b x : Nat) :
    (inPassage «ulla» = true ∧
     (context5bp18.drop 11).take 7 = ["יש", "בה", "אילנות", "בידוע", "שנחרש", "בה", "קבר"] ∧
     (words.drop 15).take 5 = ["דלמא", "אילנות", "מגואי", "וקבר", "מבראי"] ∧
     (words.drop 20).take 5 = ["כדאמר", "עולא", "בעומדין", "על", "הגבולין"]) ∧
    (a < b → interior a b x → ¬(x < a ∨ b < x) ∧ ¬interior (a+1) b a) := by
  refine ⟨by decide, ?_⟩
  unfold interior
  omega

end Talmud.MarkingAChangingHazard
