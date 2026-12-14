import VerifiedTalmud.Catalog
/-! 107b:15–16. One married off without her consent; the second flag marks consent. Rabbi Ḥanina ben Antigonos adds a test of whether she can guard her betrothal. Her act is nothing, like a seduced girl: an Israelite’s daughter married to a priest does not eat and a priest’s daughter married to an Israelite does. The Rabbi Elazar of that paragraph is not named, as several Tannaim bear the name. -/
namespace Talmud.WhichMinorMustRefuse
open Catalog

def paragraph15 : List String := ["מתני׳", "אי", "זו", "היא", "קטנה", "שצריכה", "למאן", "כל", "שהשיאוה", "אמה", "ואחיה", "לדעתה", "השיאוה", "שלא", "לדעתה", "אינה", "צריכה", "למאן", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "כל", "תינוקת", "שאינה", "יכולה", "לשמור", "קידושיה", "אינה", "צריכה", "למאן"]
def paragraph16 : List String := ["ר'", "אלעזר", "אומר", "אין", "מעשה", "קטנה", "כלום", "אלא", "כמפותה", "בת", "ישראל", "לכהן", "לא", "תאכל", "בתרומה", "בת", "כהן", "לישראל", "תאכל", "בתרומה"]

def words : List String := paragraph15 ++ paragraph16
abbrev needsRefusal (marriedByMotherOrBrothers withConsent : Bool) := marriedByMotherOrBrothers && withConsent
abbrev eatsTeruma (priestlyBorn marriedPriest : Bool) := priestlyBorn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 19).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 12).take 6 = ["השיאוה", "שלא", "לדעתה", "אינה", "צריכה", "למאן"]) ∧
    (needsRefusal m false = false ∧ needsRefusal true c = c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 41).take 6 = ["בת", "ישראל", "לכהן", "לא", "תאכל", "בתרומה"]) ∧
    (eatsTeruma false m = false ∧ eatsTeruma true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhichMinorMustRefuse
