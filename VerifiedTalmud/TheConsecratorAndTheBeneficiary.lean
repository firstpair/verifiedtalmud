import VerifiedTalmud.Catalog
/-! 2b:11–12. Use the rule reported by Rabbi Abbahu in Rabbi Yohanan’s name. Track the same individual’s two possible roles and assume the requisite redemption circumstances. Apply the cited role distinction conditionally to Rami bar Hama’s question. Leave the proof’s ultimate applicability open. -/
namespace Talmud.TheConsecratorAndTheBeneficiary
open Catalog

def paragraph11 : List String := ["ורמי", "בר", "חמא", "בהקדיש", "עובד", "כוכבים", "להתכפר", "עובד", "כוכבים", "לא", "קמיבעיא", "לי", "כי", "קמיבעיא", "לי", "בהקדיש", "עובד", "כוכבים", "ומתכפר", "בישראל", "בתר", "מקדיש", "אזלינן", "או", "בתר", "מתכפר", "אזלינן"]
def paragraph12 : List String := ["תיפשוט", "ליה", "מדר'", "אבהו", "דא\"ר", "אבהו", "א\"ר", "יוחנן", "המקדיש", "מוסיף", "חומש", "ומתכפר", "עושה", "תמורה", "והתורם", "משלו"]

def words : List String := paragraph11 ++ paragraph12
abbrev surcharge (donor _beneficiary : Bool) := donor
abbrev substitution (_donor beneficiary : Bool) := beneficiary

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 3 = ["ורמי", "בר", "חמא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 30).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 6 = ["המקדיש", "מוסיף", "חומש", "ומתכפר", "עושה", "תמורה"]) ∧
    (surcharge d b ≠ substitution d b ↔ d ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["בהקדיש", "עובד", "כוכבים", "ומתכפר", "בישראל"] ∧
     (words.drop 20).take 7 = ["בתר", "מקדיש", "אזלינן", "או", "בתר", "מתכפר", "אזלינן"] ∧
     (words.drop 38).take 3 = ["ומתכפר", "עושה", "תמורה"]) ∧
    (substitution false true = true ∧ substitution true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheConsecratorAndTheBeneficiary
