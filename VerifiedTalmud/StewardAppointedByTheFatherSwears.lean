import VerifiedTalmud.Catalog
/-! 52a:1–2. The flag says he manages their affairs as a steward or householder; he must tithe their produce. The flag says the father appointed him; the first tanna has that steward swear, Abba Shaul reverses it. -/
namespace Talmud.StewardAppointedByTheFatherSwears
open Catalog

def paragraph1 : List String := ["מתני׳", "יתומין", "שסמכו", "אצל", "בעל", "הבית", "או", "שמינה", "להן", "אביהן", "אפוטרופוס", "חייב", "לעשר", "פירותיהם"]
def paragraph2 : List String := ["אפוטרופוס", "שמינהו", "אבי", "יתומים", "ישבע", "מינוהו", "ב\"ד", "לא", "ישבע", "אבא", "שאול", "אומר", "חילוף", "הדברים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev swears (p : Person) (byFather : Bool) : Bool := if p = «abba-shaul» then !byFather else byFather
abbrev mustTithe (steward : Bool) : Bool := steward

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 23).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 6).take 8 = ["או", "שמינה", "להן", "אביהן", "אפוטרופוס", "חייב", "לעשר", "פירותיהם"]) ∧
    (mustTithe a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 23).take 4 = ["אבא", "שאול", "אומר", "חילוף"]) ∧
    (swears «abba-shaul» a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StewardAppointedByTheFatherSwears
