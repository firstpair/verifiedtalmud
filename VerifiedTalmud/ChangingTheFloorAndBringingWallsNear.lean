import VerifiedTalmud.Catalog
/-! 4a:1–2, 4a:5, 4a:8–11, 4a:14–15. Assume the minimum clearance is independently met. Take nullified straw or earth as a lasting fill and the cushions as disregarded even after declaration. Partition the relevant area into shade from the hanging leaves and sun. The stated strict inequality excludes equality. Fix the required platform area, height and the other walls. Apply the same strict upper bound as in the roof opening, measuring in cubits. Use x and y as two gaps in cubits for existing walls and z in handbreadths at the excavation. The largest existing gap must qualify and the new wall has its own three-handbreadth test. -/
namespace Talmud.ChangingTheFloorAndBringingWallsNear
open Catalog

def paragraph1 : List String := ["ואע\"ג", "דבטלינהו", "[לכולהו]", "משום", "דבטלה", "דעתו", "אצל", "כל", "אדם"]
def paragraph2 : List String := ["תבן", "ובטלו", "הוי", "מיעוט", "וכל", "שכן", "עפר", "ובטלו"]
def paragraph5 : List String := ["היתה", "גבוהה", "מעשרים", "אמה", "והוצין", "יורדין", "בתוך", "כ'", "אמה", "אם", "צלתם", "מרובה", "מחמתם", "כשרה", "ואם", "לאו", "פסולה"]
def paragraph8 : List String := ["היתה", "גבוהה", "מעשרים", "אמה", "ובנה", "בה", "איצטבא", "כנגד", "דופן", "האמצעי", "על", "פני", "כולה", "ויש", "בה", "הכשר", "סוכה", "כשרה"]
def paragraph9 : List String := ["ומן", "הצד", "אם", "יש", "משפת", "איצטבא", "לכותל", "ד\"א", "פסולה", "פחות", "מארבע", "אמות", "כשרה"]
def paragraph10 : List String := ["מאי", "קא", "משמע", "לן", "דאמרינן", "דופן", "עקומה", "תנינא", "בית", "שנפחת", "וסיכך", "על", "גביו", "אם", "יש", "מן", "הכותל", "לסיכוך", "ד\"א", "פסולה", "הא", "פחות", "מכאן", "כשרה"]
def paragraph11 : List String := ["מהו", "דתימא", "התם", "הוא", "דחזיא", "לדופן", "אבל", "הכא", "דלא", "חזיא", "לדופן", "אימא", "לא", "קמ\"ל"]
def paragraph14 : List String := ["מהו", "דתימא", "דופן", "עקומה", "מרוח", "אחת", "אמרינן", "אבל", "כל", "רוח", "ורוח", "לא", "קא", "משמע", "לן"]
def paragraph15 : List String := ["היתה", "פחותה", "מי'", "טפחים", "וחקק", "בה", "כדי", "להשלימה", "לעשרה", "אם", "יש", "משפת", "חקק", "ולכותל", "ג'", "טפחים", "פסולה"]
def context3bp13 : List String := ["היתה", "גבוהה", "מעשרים", "אמה", "ובא", "למעטה", "בכרים", "וכסתות", "לא", "הוי", "מיעוט"]
def context4ap12 : List String := ["היתה", "גבוהה", "מכ'", "אמה", "ובנה", "איצטבא", "באמצעיתה", "אם", "יש", "משפת", "איצטבא", "ולדופן", "ארבע", "אמות", "לכל", "רוח", "ורוח", "פסולה", "פחות", "מארבע", "אמות", "כשרה"]
def context4bp1 : List String := ["פחות", "משלשה", "טפחים", "כשרה"]
def context4bp3 : List String := ["התם", "דאיתיה", "לדופן", "פחות", "מארבע", "אמות", "סגיא", "הכא", "לשוויי", "לדופן", "פחות", "משלשה", "טפחים", "אין", "אי", "לא", "לא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph14 ++ paragraph15

def floorHeight (h fill : Nat) (lasting : Bool) := if lasting then h-fill else h
def near (span limit : Nat) := decide (span < limit)

theorem durableReduction (h f : Nat) :
    ((context3bp13.drop 6).take 5 = ["בכרים", "וכסתות", "לא", "הוי", "מיעוט"] ∧
     (words.drop 0).take 3 = ["ואע\"ג", "דבטלינהו", "[לכולהו]"] ∧
     (words.drop 9).take 8 = ["תבן", "ובטלו", "הוי", "מיעוט", "וכל", "שכן", "עפר", "ובטלו"]) ∧
    (20 < h → (floorHeight h f true ≤ 20 ↔ h ≤ 20+f) ∧ 20 < floorHeight h f false) := by
  refine ⟨by decide, ?_⟩
  simp [floorHeight] <;> omega

theorem shadeAtTheLevel (s l area : Nat) :
    ((words.drop 21).take 13 = ["והוצין", "יורדין", "בתוך", "כ'", "אמה", "אם", "צלתם", "מרובה", "מחמתם", "כשרה", "ואם", "לאו", "פסולה"]) ∧
    (s + l = area → (l < s ↔ area < 2*s) ∧ (s = l → 2*s = area)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem sidePlatform (gap : Nat) :
    ((words.drop 38).take 6 = ["ובנה", "בה", "איצטבא", "כנגד", "דופן", "האמצעי"] ∧
     (words.drop 61).take 4 = ["פחות", "מארבע", "אמות", "כשרה"] ∧
     (words.drop 69).take 3 = ["דאמרינן", "דופן", "עקומה"] ∧
     (words.drop 95).take 8 = ["אבל", "הכא", "דלא", "חזיא", "לדופן", "אימא", "לא", "קמ\"ל"]) ∧
    (near gap 4 = true ↔ gap ≤ 3) := by
  refine ⟨by decide, ?_⟩
  simp [near] <;> omega

theorem twoDifferentLimits (x y z : Nat) :
    ((context4ap12.drop 12).take 5 = ["ארבע", "אמות", "לכל", "רוח", "ורוח"] ∧
     (context4bp1.drop 0).take 4 = ["פחות", "משלשה", "טפחים", "כשרה"] ∧
     (context4bp3.drop 7).take 6 = ["הכא", "לשוויי", "לדופן", "פחות", "משלשה", "טפחים"] ∧
     (words.drop 105).take 13 = ["דופן", "עקומה", "מרוח", "אחת", "אמרינן", "אבל", "כל", "רוח", "ורוח", "לא", "קא", "משמע", "לן"] ∧
     (words.drop 127).take 8 = ["אם", "יש", "משפת", "חקק", "ולכותל", "ג'", "טפחים", "פסולה"]) ∧
    ((near (max x y) 4 && near z 3) = true ↔ x < 4 ∧ y < 4 ∧ z < 3) := by
  refine ⟨by decide, ?_⟩
  simp [near] <;> omega

end Talmud.ChangingTheFloorAndBringingWallsNear
