import VerifiedTalmud.Catalog
/-! 35a:12–13. The Temple service overrides Shabbat, and burying a met mitzva overrides the service, so it should override Shabbat. The flags mark the two premises. A nazirite going to slaughter his Paschal offering does not become impure for his sister, but does for a met mitzva. The first flag marks a relative, the second a met mitzva. -/
namespace Talmud.MetMitzvaBurialAndShabbat
open Catalog

def paragraph12 : List String := ["א\"ל", "ר\"ל", "לר'", "יוחנן", "ותהא", "קבורת", "מת", "מצוה", "דוחה", "שבת", "מק\"ו", "ומה", "עבודה", "שדוחה", "שבת", "קבורת", "מת", "מצוה", "דוחה", "אותה", "מולאחותו"]
def paragraph13 : List String := ["כדתני'", "(במדבר", "ו,", "ז)", "לאביו", "ולאמו", "לאחיו", "ולאחותו", "מה", "ת\"ל", "הרי", "שהיה", "הולך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו"]

def words : List String := paragraph12 ++ paragraph13
abbrev buryOnShabbat (overridesService serviceOverridesShabbat : Bool) : Bool := overridesService && serviceOverridesShabbat
abbrev becomesImpure (forSister metMitzva : Bool) : Bool := metMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 9 = ["ומה", "עבודה", "שדוחה", "שבת", "קבורת", "מת", "מצוה", "דוחה", "אותה"]) ∧
    (buryOnShabbat true true = true ∧ buryOnShabbat false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["לאביו", "ולאמו", "לאחיו", "ולאחותו"]) ∧
    (becomesImpure s true = true ∧ becomesImpure true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MetMitzvaBurialAndShabbat
