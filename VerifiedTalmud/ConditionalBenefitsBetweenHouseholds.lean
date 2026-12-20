import VerifiedTalmud.Catalog
/-! 89b:3. Use two independent examples. Preparing for the husband triggers the restriction concerning the fathers. Preparing for either father triggers the restriction concerning the husband. Compare which beneficiaries are affected after reversing the acts. On the first example compare the Sages’ advance annulment with waiting for activation, assuming all other conditions of annulment are satisfied. -/
namespace Talmud.ConditionalBenefitsBetweenHouseholds
open Catalog

def words : List String := ["מתני׳", "קונם", "שאיני", "נהנה", "לאבא", "ולאביך", "אם", "עושה", "אני", "על", "פיך", "שאיני", "נהנית", "לך", "אם", "עושה", "אני", "על", "פי", "אבא", "וע\"פ", "אביך", "הרי", "זה", "יפר"]
def context89bp4 : List String := ["גמ׳", "תניא", "שאיני", "נהנית", "לאבא", "ולאביך", "אם", "אני", "עושה", "לפיך", "ר'", "נתן", "אומר", "לא", "יפר", "וחכ\"א", "יפר"]


def activated (forHusband forFather : Bool) := (forHusband,forFather)
def mayAnnul (anticipatory triggered : Bool) := anticipatory || triggered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context89bp4.drop 11).take 4 = ["נתן", "אומר", "לא", "יפר"]) else
  false

theorem reciprocity (h f : Bool) :
    ((words.drop 1).take 10 = ["קונם", "שאיני", "נהנה", "לאבא", "ולאביך", "אם", "עושה", "אני", "על", "פיך"] ∧
     (words.drop 11).take 11 = ["שאיני", "נהנית", "לך", "אם", "עושה", "אני", "על", "פי", "אבא", "וע\"פ", "אביך"]) ∧
    ((activated h f).1 ≠ (activated h f).2 ↔ (h || f) = true ∧ (h && f) = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem anticipation (t : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (context89bp4.drop 15).take 2 = ["וחכ\"א", "יפר"] ∧
     (words.drop 22).take 3 = ["הרי", "זה", "יפר"]) ∧
    (mayAnnul true t ≠ mayAnnul false t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ConditionalBenefitsBetweenHouseholds
