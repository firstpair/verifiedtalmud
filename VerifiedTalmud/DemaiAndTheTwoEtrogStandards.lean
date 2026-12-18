import VerifiedTalmud.Catalog
/-! 34b:8. The lenient flag selects Beit Hillel on demai. Independent defects such as theft still exclude the fruit. Pure teruma and second tithe in Jerusalem illustrate initial restraint despite validity after the fact. Apply the restriction to an otherwise valid fruit. -/
namespace Talmud.DemaiAndTheTwoEtrogStandards
open Catalog

def words : List String := ["מתני׳", "אתרוג", "הגזול", "והיבש", "פסול", "של", "אשרה", "ושל", "עיר", "הנדחת", "פסול", "של", "ערלה", "פסול", "של", "תרומה", "טמאה", "פסול", "של", "תרומה", "טהורה", "לא", "יטול", "ואם", "נטל", "כשר", "של", "דמאי", "ב\"ש", "פוסלין", "וב\"ה", "מכשירין", "של", "מעשר", "שני", "בירושלים", "לא", "יטול", "ואם", "נטל", "כשר"]

abbrev fit2093 (disqualified demai lenient : Bool) := !disqualified && (!demai || lenient)

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 28).take 1 = ["ב\"ש"]) else
  if p = «hillel» then decide ((words.drop 30).take 1 = ["וב\"ה"]) else
  false

theorem textualCase (x d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 1).take 4 = ["אתרוג", "הגזול", "והיבש", "פסול"] ∧
     (words.drop 26).take 6 = ["של", "דמאי", "ב\"ש", "פוסלין", "וב\"ה", "מכשירין"]) ∧
    (fit2093 x d true ≠ fit2093 x d false ↔ x = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases d <;> decide

theorem consequence (x d h r : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 18).take 8 = ["של", "תרומה", "טהורה", "לא", "יטול", "ואם", "נטל", "כשר"] ∧
     (words.drop 32).take 9 = ["של", "מעשר", "שני", "בירושלים", "לא", "יטול", "ואם", "נטל", "כשר"]) ∧
    ((fit2093 x d h && !r) ≠ fit2093 x d h ↔ r = true ∧ x = false ∧ (d = false ∨ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases d <;> cases h <;> cases r <;> decide

end Talmud.DemaiAndTheTwoEtrogStandards
