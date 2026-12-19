import VerifiedTalmud.Catalog
/-! 17b:5–6, 17b:8–9, 17b:11, 17b:17, 17b:20–22. Favoring a derived rule among two primary categories does not suffice. Continuing the previous topic, foot, can give it priority independently. Take even losses measured by a half share. For ordinary scattering the difference is precisely one half. The anonymous half assessment agrees with the Rabbis for indirect damage. It differs from direct contact for any positive loss. Keep losses separate. The full amount for direct damage to the rope is unchanged when the disputed timing changes the amount for the bucket. For the very same half and full amounts, vary either when the moving vessel counts as broken or the view of pebbles. The alternative over the page defeats uniqueness. -/
namespace Talmud.ValueOfThrownPebbles
open Catalog

def paragraph5 : List String := ["אי", "הכי", "רישא", "נמי", "ליתני", "ההיא", "דלא", "כתיבא", "ברישא", "הכי", "השתא", "התם", "אידי", "ואידי", "אבות", "נינהו", "הך", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה", "הכא", "שביק", "אב", "ותני", "תולדה"]
def paragraph6 : List String := ["איבעית", "אימא", "איידי", "דסליק", "מרגל", "פתח", "ברגל"]
def paragraph8 : List String := ["הזיק", "פשיטא", "אלא", "אימא", "התיז", "והזיק", "משלם", "נזק", "שלם"]
def paragraph9 : List String := ["צרורות", "מאן", "דכר", "שמיהו", "חסורי", "מחסרא", "והכי", "קתני", "צרורות", "כי", "אורחייהו", "חצי", "נזק", "וחזיר", "שהיה", "נובר", "באשפה", "והתיז", "והזיק", "משלם", "חצי", "נזק", "סומכוס", "אומר", "צרורות", "וחזיר", "שהיה", "נובר", "באשפה", "והתיז", "והזיק", "משלם", "נזק", "שלם"]
def paragraph11 : List String := ["תניא", "אידך", "תרנגול", "שהיה", "מפריח", "ממקום", "למקום", "ויצתה", "רוח", "מתחת", "כנפיו", "ושיברה", "את", "הכלים", "משלם", "חצי", "נזק", "סתמא", "כרבנן"]
def paragraph17 : List String := ["תנו", "רבנן", "תרנגולים", "שהיו", "מחטטין", "בחבל", "דלי", "ונפסק", "החבל", "ונשבר", "הדלי", "משלמין", "נזק", "שלם"]
def paragraph20 : List String := ["ת\"ש", "הידוס", "אינו", "מועד", "וי\"א", "ה\"ז", "מועד"]
def paragraph21 : List String := ["הידוס", "ס\"ד", "אלא", "לאו", "הידוס", "והתיז", "ובהא", "קמפלגי", "דמר", "סבר", "בתר", "מעיקרא", "אזלינן", "ומר", "סבר", "בתר", "תבר", "מנא", "אזלינן"]
def paragraph22 : List String := ["לא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph11 ++ paragraph17 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context17bp9 : List String := ["צרורות", "מאן", "דכר", "שמיהו", "חסורי", "מחסרא", "והכי", "קתני", "צרורות", "כי", "אורחייהו", "חצי", "נזק", "וחזיר", "שהיה", "נובר", "באשפה", "והתיז", "והזיק", "משלם", "חצי", "נזק", "סומכוס", "אומר", "צרורות", "וחזיר", "שהיה", "נובר", "באשפה", "והתיז", "והזיק", "משלם", "נזק", "שלם"]
def context17bp18 : List String := ["בעי", "רבא", "דרסה", "על", "כלי", "ולא", "שברתו", "ונתגלגל", "למקום", "אחר", "ונשבר", "מהו", "בתר", "מעיקרא", "אזלינא", "וגופיה", "הוא", "או", "דלמא", "בתר", "תבר", "מנא", "אזלינא", "וצרורות", "נינהו"]
def context18ap1 : List String := ["בהתיז", "צרורות", "ובפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי"]
def first (bothPrimary inferred recent : Bool) := if recent then true else bothPrimary && inferred
def award (direct sumakhos : Bool) (half : Nat) := if direct || sumakhos then 2 * half else half
def delayed (atStart sumakhos : Bool) (half : Nat) := award atStart sumakhos half
def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((context17bp9.drop 22).take 3 = ["סומכוס", "אומר", "צרורות"]) else
  if p = «rava» then decide ((context17bp18.drop 0).take 5 = ["בעי", "רבא", "דרסה", "על", "כלי"]) else
  false

theorem orderOfCases  :
    ((words.drop 22).take 5 = ["הכא", "שביק", "אב", "ותני", "תולדה"] ∧
     (words.drop 29).take 5 = ["איידי", "דסליק", "מרגל", "פתח", "ברגל"]) ∧
    (first false true false = false ∧ first false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem pig (n : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 36).take 4 = ["אלא", "אימא", "התיז", "והזיק"] ∧
     (words.drop 65).take 4 = ["סומכוס", "אומר", "צרורות", "וחזיר"]) ∧
    (award false true n - award false false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [award]; omega

theorem wind (n : Nat) :
    ((words.drop 84).take 4 = ["ויצתה", "רוח", "מתחת", "כנפיו"]) ∧
    (0 < n → award false false n < award true false n) := by
  refine ⟨by decide, ?_⟩
  simp [award]; omega

theorem rope (r b : Nat) :
    ((words.drop 103).take 4 = ["ונפסק", "החבל", "ונשבר", "הדלי"]) ∧
    (award true false r + delayed true false b = award true false r + delayed false false b + b) := by
  refine ⟨by decide, ?_⟩
  simp [award, delayed]; omega

theorem twoExplanations  :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 111).take 3 = ["הידוס", "אינו", "מועד"] ∧
     (words.drop 132).take 4 = ["בתר", "תבר", "מנא", "אזלינן"] ∧
     (words.drop 136).take 1 = ["לא"]) ∧
    (((context18ap1.drop 0).take 6 = ["בהתיז", "צרורות", "ובפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי"]) ∧ ((delayed false false 1, delayed true false 1) = (award false false 1, award false true 1) ∧ delayed false false 1 ≠ delayed true false 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValueOfThrownPebbles
