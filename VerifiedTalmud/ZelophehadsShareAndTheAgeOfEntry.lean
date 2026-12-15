import VerifiedTalmud.Catalog
/-! 119a:1–3. In the argument concerning Zelophehad, only land already held yields the extra unit. Among entrants distinguish taking personally from taking through grandparents. -/
namespace Talmud.ZelophehadsShareAndTheAgeOfEntry
open Catalog

def paragraph1 : List String := ["לעולם", "בתי", "אבות", "קא", "חשיב", "והא", "קא", "משמע", "לן", "דבנות", "צלפחד", "נטלו", "חלק", "בכורה", "אלמא", "א\"י", "מוחזקת", "היא"]
def paragraph2 : List String := ["אמר", "מר", "והבנים", "נטלו", "בזכות", "אבי", "אביהם", "ובזכות", "אבי", "אמותיהן", "והתניא", "בזכות", "עצמן", "לא", "קשיא", "הא", "כמאן", "דאמר", "ליוצאי", "מצרים", "הא", "כמאן", "דאמר", "לבאי", "הארץ"]
def paragraph3 : List String := ["ואיבעית", "אימא", "הא", "והא", "לבאי", "הארץ", "ולא", "קשיא", "הא", "דהוה", "בן", "עשרים", "הא", "דלא", "הוה", "בן", "עשרים:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev extra (held : Bool) (unit : Nat) := if held then unit else 0
abbrev own (age : Nat) := 20 ≤ age

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 10).take 1 = ["צלפחד"]) else
  false

theorem textualCase (u : Nat) :
    (inPassage «zelophehad» = true ∧
     (words.drop 9).take 9 = ["דבנות", "צלפחד", "נטלו", "חלק", "בכורה", "אלמא", "א\"י", "מוחזקת", "היא"]) ∧
    (extra false u = 0 ∧ (0 < extra true u ↔ 0 < u)) := by
  refine ⟨by decide, ?_⟩
  simp [extra]

theorem consequence (n : Nat) :
    (inPassage «zelophehad» = true ∧
     (words.drop 45).take 4 = ["הא", "והא", "לבאי", "הארץ"] ∧
     (words.drop 51).take 9 = ["הא", "דהוה", "בן", "עשרים", "הא", "דלא", "הוה", "בן", "עשרים:"]) ∧
    ((¬ own n ∧ own (n+1)) ↔ n = 19) := by
  refine ⟨by decide, ?_⟩
  unfold own
  omega

end Talmud.ZelophehadsShareAndTheAgeOfEntry
