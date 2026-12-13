import VerifiedTalmud.Catalog
/-! 25a:2–3. One reading reserves the distance requirement for the west. The other bars the west altogether and requires fifty cubits elsewhere. Both permit a nonwestern site at exactly fifty. The two tests disagree at near sites outside the west and distant sites on the west. No site satisfies only the stricter test. -/
namespace Talmud.AkivaAndTheWestSideOfTown
open Catalog

def paragraph2 : List String := ["מתני׳", "מרחיקין", "את", "הנבלות", "ואת", "הקברות", "ואת", "הבורסקי", "מן", "העיר", "חמשים", "אמה", "אין", "עושין", "בורסקי", "אלא", "למזרח", "העיר", "רבי", "עקיבא", "אומר", "לכל", "רוח", "הוא", "עושה", "חוץ", "ממערבה", "ומרחיק", "חמשים", "אמה", "ומרחיקין", "את", "המשרה", "מן", "הירק", "ואת", "הכרישין", "מן", "הבצלים", "ואת", "החרדל", "מן", "הדבורים", "ורבי", "יוסי", "מתיר", "בחרדל:"]
def paragraph3 : List String := ["גמ׳", "איבעיא", "להו", "ר'", "עקיבא", "היכי", "קאמר", "לכל", "רוח", "הוא", "עושה", "וסומך", "חוץ", "ממערבה", "דמרחיק", "נ'", "אמה", "ועושה", "או", "דלמא", "לכל", "רוח", "הוא", "עושה", "ומרחיק", "חמשים", "אמה", "חוץ", "ממערבה", "דאינו", "עושה", "כלל"]

def words : List String := paragraph2 ++ paragraph3
abbrev one (west : Bool) (d : Nat) := west = false ∨ 50 ≤ d
abbrev two (west : Bool) (d : Nat) := west = false ∧ 50 ≤ d

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (w : Bool) (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 54).take 5 = ["לכל", "רוח", "הוא", "עושה", "וסומך"] ∧
     (words.drop 67).take 7 = ["לכל", "רוח", "הוא", "עושה", "ומרחיק", "חמשים", "אמה"]) ∧
    ((one w d ∧ two w d) ↔ w = false ∧ 50 ≤ d) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [one,two]

theorem consequence (w : Bool) (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 2 = ["חוץ", "ממערבה"] ∧
     (words.drop 76).take 3 = ["דאינו", "עושה", "כלל"]) ∧
    ((one w d ∧ ¬ two w d) ↔ (w = true ↔ 50 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [one,two]

end Talmud.AkivaAndTheWestSideOfTown
