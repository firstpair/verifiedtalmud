import VerifiedTalmud.Catalog
/-! 60a:9–10. Each of stature, consent and form counts once. The first flag marks that the trees were told “by its kind”, the second that the grasses inferred it for themselves. Once the trees were told, the grasses applied it by an a fortiori argument. -/
namespace Talmud.CreatedInFullStature
open Catalog

def paragraph9 : List String := ["מסייע", "ליה", "לר'", "יהושע", "בן", "לוי", "דאמר", "ריב\"ל", "כל", "מעשה", "בראשית", "בקומתן", "נבראו", "בדעתן", "נבראו", "בצביונם", "נבראו", "שנאמר", "(בראשית", "ב,", "א)", "ויכולו", "השמים", "והארץ", "וכל", "צבאם", "אל", "תקרי", "צבאם", "אלא", "צביונם"]
def paragraph10 : List String := ["דרש", "רבי", "חנינא", "בר", "פפא", "(תהלים", "קד,", "לא)", "יהי", "כבוד", "ה'", "לעולם", "ישמח", "ה'", "במעשיו", "פסוק", "זה", "שר", "העולם", "אמרו", "בשעה", "שאמר", "הקב\"ה", "(בראשית", "א,", "יב)", "למינהו", "באילנות", "נשאו", "דשאים", "קל", "וחומר", "בעצמן"]

def words : List String := paragraph9 ++ paragraph10
abbrev features (stature consent form : Nat) : Nat := stature + consent + form
abbrev byKind (treesTold grassesInferred : Bool) : Bool := treesTold || grassesInferred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 4 = ["יהושע", "בן", "לוי", "דאמר"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 31).take 5 = ["דרש", "רבי", "חנינא", "בר", "פפא"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 11).take 6 = ["בקומתן", "נבראו", "בדעתן", "נבראו", "בצביונם", "נבראו"]) ∧
    (a = 1 → features a 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  unfold features
  omega

theorem consequence (t g : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 59).take 5 = ["נשאו", "דשאים", "קל", "וחומר", "בעצמן"]) ∧
    (byKind true g = true ∧ (byKind t g = false ↔ t = false ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

end Talmud.CreatedInFullStature
