import VerifiedTalmud.Catalog
/-! 20a:7–8. The Mishnah lists one, two and three years. The second and third are written as numeral letters in this text. One kav is set against nine. The nine is written as a numeral letter in this text. -/
namespace Talmud.MeritSuspendsYears
open Catalog

def paragraph7 : List String := ["אם", "יש", "לה", "זכות", "היתה", "תולה", "לה", "יש", "זכות", "תולה", "שנה", "אחת", "יש", "זכות", "תולה", "ב'", "שנים", "יש", "זכות", "תולה", "ג'", "שנים", "מכאן", "אומר", "בן", "עזאי", "חייב", "אדם", "ללמד", "את", "בתו", "תורה", "שאם", "תשתה", "תדע", "שהזכות", "תולה", "לה", "ר\"א", "אומר", "כל", "המלמד", "בתו", "תורה", "(כאילו)", "לומדה", "תפלות"]
def paragraph8 : List String := ["ר'", "יהושע", "אומר", "רוצה", "אשה", "בקב", "ותפלות", "מט'", "קבין", "ופרישות", "הוא", "היה", "אומר", "חסיד", "שוטה", "ורשע", "ערום", "ואשה", "פרושה", "ומכות", "פרושין", "הרי", "אלו", "מבלי", "עולם"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 24).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 48).take 2 = ["יהושע", "אומר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 5 = ["יש", "זכות", "תולה", "שנה", "אחת"]) ∧
    (a = 1 → b = 2 → c = 3 → a < b ∧ b < c ∧ a + b + c = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k n : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 50).take 4 = ["רוצה", "אשה", "בקב", "ותפלות"]) ∧
    (k = 1 → n = 9 → k < n ∧ n - k = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeritSuspendsYears
