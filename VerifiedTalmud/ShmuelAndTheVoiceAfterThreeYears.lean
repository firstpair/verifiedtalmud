import VerifiedTalmud.Catalog
/-! 13b:10. In the heavenly voice’s answer reported by Shmuel, both schools are acknowledged. Among them only Beit Shammai is acknowledged without its position being adopted. Among the rival claims to govern practice, any two schools selected by the announced ruling coincide even though acknowledgment is shared. -/
namespace Talmud.ShmuelAndTheVoiceAfterThreeYears
open Catalog

def words : List String := ["א\"ר", "אבא", "אמר", "שמואל", "שלש", "שנים", "נחלקו", "ב\"ש", "וב\"ה", "הללו", "אומרים", "הלכה", "כמותנו", "והללו", "אומרים", "הלכה", "כמותנו", "יצאה", "בת", "קול", "ואמרה", "אלו", "ואלו", "דברי", "אלהים", "חיים", "הן", "והלכה", "כב\"ה"]

def acknowledged (_hillel : Bool) := true
def followed (hillel : Bool) := hillel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 1 = ["אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 6 = ["אלו", "ואלו", "דברי", "אלהים", "חיים", "הן"] ∧
     (words.drop 27).take 2 = ["והלכה", "כב\"ה"]) ∧
    ((acknowledged h = true ∧ followed h = false) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["שלש", "שנים", "נחלקו", "ב\"ש", "וב\"ה"] ∧
     (words.drop 27).take 2 = ["והלכה", "כב\"ה"]) ∧
    (acknowledged a = acknowledged b ∧ (followed a = true → followed b = true → a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShmuelAndTheVoiceAfterThreeYears
