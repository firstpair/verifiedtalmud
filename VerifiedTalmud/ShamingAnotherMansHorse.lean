import VerifiedTalmud.Catalog
/-! 66a:5. The flags record that the victim can feel shame and that the owner has a claim to shame payment by ownership alone, as the reading of Rabbi Yehuda ben Beteira would imply. A horse feels no shame, so a payment owed only through the owner’s claim exposes the reading. -/
namespace Talmud.ShamingAnotherMansHorse
open Catalog

def words : List String := ["בושתה", "ופגמה:", "מתקיף", "לה", "רבא", "בר", "רב", "חנן", "אלא", "מעתה", "בייש", "סוסתו", "של", "חבירו", "ה\"נ", "דבעי", "למיתן", "ליה", "בושת", "וסוס", "בר", "בושת", "הוא", "אלא", "רקק", "בבגדו", "של", "חבירו", "הכי", "נמי", "דבעי", "למיתן", "ליה", "בושת"]

abbrev owedShame (victimFeelsShame ownerClaim : Bool) := victimFeelsShame || ownerClaim
abbrev absurd (feels ownerClaim : Bool) := !feels && owedShame feels ownerClaim

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 2).take 6 = ["מתקיף", "לה", "רבא", "בר", "רב", "חנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (words.drop 10).take 9 = ["בייש", "סוסתו", "של", "חבירו", "ה\"נ", "דבעי", "למיתן", "ליה", "בושת"]) ∧
    (owedShame false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f o : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (words.drop 19).take 4 = ["וסוס", "בר", "בושת", "הוא"]) ∧
    (absurd f o = true ↔ f = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.ShamingAnotherMansHorse
