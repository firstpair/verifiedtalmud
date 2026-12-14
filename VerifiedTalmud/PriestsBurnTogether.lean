import VerifiedTalmud.Catalog
/-! 14a:2–3. Give each piece a severity in one scale, larger meaning more severe, and suppose the lesser piece takes on the severity of the greater. Order three severities on the same scale. The oil is below the meat of the first case and the lamp is at least as severe as the greater piece there. -/
namespace Talmud.PriestsBurnTogether
open Catalog

def paragraph2 : List String := ["מתני׳", "רבי", "חנינא", "סגן", "הכהנים", "אומר", "מימיהם", "של", "כהנים", "לא", "נמנעו", "מלשרוף", "את", "הבשר", "שנטמא", "בוולד", "הטומאה", "עם", "הבשר", "שנטמא", "באב", "הטומאה", "אע\"פ", "שמוסיפין", "טומאה", "על", "טומאתו"]
def paragraph3 : List String := ["הוסיף", "ר'", "עקיבא", "ואמר", "מימיהם", "של", "כהנים", "לא", "נמנעו", "מלהדליק", "את", "השמן", "שנפסל", "בטבול", "יום", "בנר", "שנטמא", "בטמא", "מת", "אף", "על", "פי", "שמוסיפין", "טומאה", "על", "טומאתו"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 2).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  if p = «rabbi-akiva» then decide ((words.drop 29).take 1 = ["עקיבא"]) else
  false

theorem textualCase (w s r : Nat) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 11 = ["מלשרוף", "את", "הבשר", "שנטמא", "בוולד", "הטומאה", "עם", "הבשר", "שנטמא", "באב", "הטומאה"]) ∧
    (w < s → r = s → w < r ∧ r - w = s - w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 10 = ["מלהדליק", "את", "השמן", "שנפסל", "בטבול", "יום", "בנר", "שנטמא", "בטמא", "מת"]) ∧
    (a < b → b ≤ c → a < c ∧ b - a ≤ c - a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriestsBurnTogether
