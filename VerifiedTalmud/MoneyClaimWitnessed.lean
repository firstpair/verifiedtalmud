import VerifiedTalmud.Catalog
/-! 47b:6. The first flag marks a claim for the money, as opposed to the land. The second marks witnesses who saw the money counted out. A false second flag stands for witnesses who heard only an admission. -/
namespace Talmud.MoneyClaimWitnessed
open Catalog

def words : List String := ["ורב", "ביבי", "מסיים", "בה", "משמיה", "דרב", "נחמן", "קרקע", "אין", "לו", "אבל", "מעות", "יש", "לו", "במה", "דברים", "אמורים", "שאמרו", "עדים", "בפנינו", "מנה", "לו", "אבל", "אמרו", "עדים", "בפנינו", "הודה", "לו", "לא", "כדרב", "כהנא", "דאמר", "אי", "לאו", "דאודי", "ליה", "הוה", "ממטי", "ליה", "לדידיה", "ולחמריה", "לשחוור"]

abbrev recovers (money counted : Bool) := money && counted

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 1).take 1 = ["ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 1 = ["נחמן"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 7 = ["קרקע", "אין", "לו", "אבל", "מעות", "יש", "לו"]) ∧
    (recovers m c = true ↔ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 7 = ["אבל", "אמרו", "עדים", "בפנינו", "הודה", "לו", "לא"]) ∧
    (recovers true c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MoneyClaimWitnessed
