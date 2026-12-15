import VerifiedTalmud.Catalog
/-! 9a:1–2. The number is days before the Festival; the flag says whether it was made expressly for the Festival. Thirty days or more without that designation makes it old; made for the Festival it is never old, even a year earlier. First flag: the sukka is old; second: it was designated for the Festival. Beit Shammai require a sukka made for the sake of the Festival (Leviticus 23:34), so an old undesignated one is unfit. -/
namespace Talmud.OldSukkaAndTheFestivalsName
open Catalog

def paragraph1 : List String := ["מתני׳", "סוכה", "ישנה", "בית", "שמאי", "פוסלין", "ובית", "הלל", "מכשירין", "ואיזו", "היא", "סוכה", "ישנה", "כל", "שעשאה", "קודם", "לחג", "שלשים", "יום", "אבל", "אם", "עשאה", "לשם", "חג", "אפילו", "מתחילת", "השנה", "כשרה:"]
def paragraph2 : List String := ["גמ׳", "מ\"ט", "דבית", "שמאי", "אמר", "קרא", "(ויקרא", "כג,", "לד)", "חג", "הסוכות", "שבעת", "ימים", "לה'", "סוכה", "העשויה", "לשם", "חג", "בעינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev oldSukka (daysBefore : Nat) (forFestival : Bool) : Bool := decide (30 ≤ daysBefore) && !forFestival
abbrev fitForShammai (old designated : Bool) : Bool := !old || designated

theorem textualCase (f : Bool) :
    ((words.drop 13).take 6 = ["כל", "שעשאה", "קודם", "לחג", "שלשים", "יום"]) ∧
    (oldSukka 30 false = true ∧ oldSukka 29 f = false ∧ oldSukka 365 true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    ((words.drop 42).take 5 = ["סוכה", "העשויה", "לשם", "חג", "בעינן"]) ∧
    (fitForShammai true false = false ∧ fitForShammai false d = true ∧ fitForShammai true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OldSukkaAndTheFestivalsName
