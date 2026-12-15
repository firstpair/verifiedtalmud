import VerifiedTalmud.Catalog
/-! 79a:1–3. Treat silent intention separately from the final interpretation of ordinary silence. Assume a timely decision and no prior disposition. Read the abbreviated attribution as Rabbi Yohanan following the aligned translation. A petition is distinct from unilateral reversal. -/
namespace Talmud.RatificationSilenceAndRecourse
open Catalog

def paragraph1 : List String := ["שהשתיקה", "מקיימת", "ואין", "שתיקה", "מבטלת", "קיים", "בלבו", "קיים", "הפר", "בלבו", "אינו", "מופר", "קיים", "אין", "יכול", "להפר", "הפר", "אין", "יכול", "לקיים", "קתני", "שהשתיקה", "מקיימת", "מאי", "לאו", "בשותק", "על", "מנת", "למיקט"]
def paragraph2 : List String := ["לא", "בשותק", "על", "מנת", "לקיים", "היינו", "קיים", "בלבו", "קיים", "אלא", "בשותק", "סתם"]
def paragraph3 : List String := ["אשכחן", "חומר", "בהקם", "מבהפר", "בהפר", "מבהקם", "מנא", "לן", "אר\"י", "נשאלין", "על", "ההקם", "ואין", "נשאלין", "על", "ההפר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev effective (ratify spoken : Bool) := ratify || spoken
abbrev canPetition (ratify spoken : Bool) := effective ratify spoken && ratify

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["אר\"י"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 7 = ["קיים", "בלבו", "קיים", "הפר", "בלבו", "אינו", "מופר"] ∧
     (words.drop 38).take 3 = ["אלא", "בשותק", "סתם"]) ∧
    (effective r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 8 = ["אר\"י", "נשאלין", "על", "ההקם", "ואין", "נשאלין", "על", "ההפר"]) ∧
    (effective r true = true ∧ (canPetition r true = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RatificationSilenceAndRecourse
