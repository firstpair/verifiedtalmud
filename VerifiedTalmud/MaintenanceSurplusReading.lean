import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 87b:6–7. The flags mark a Hebrew slave and a daughter. The argument limits the power to withhold food to a Canaanite slave. Let e be earnings and m the cost of maintenance in the same coin, with earnings at least covering maintenance. -/
namespace Talmud.MaintenanceSurplusReading
open Catalog

def paragraph6 : List String := ["ואפי'", "למ\"ד", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "הני", "מילי", "בעבד", "כנעני", "דאמר", "ליה", "עביד", "עבידתא", "כולי", "יומא", "ולאורתא", "זיל", "סחר", "ואכול", "אבל", "עבד", "עברי", "דכתיב", "(דברים", "טו,", "טז)", "כי", "טוב", "לו", "עמך", "עמך", "במאכל", "עמך", "במשתה", "לא", "כל", "שכן", "בתו"]
def paragraph7 : List String := ["כדאמר", "רבא", "בריה", "דרב", "עולא", "לא", "נצרכה", "אלא", "להעדפה", "ה\"נ", "לא", "נצרכה", "אלא", "להעדפה"]

def words : List String := paragraph6 ++ paragraph7
abbrev maintained (hebrewSlave daughter : Bool) := hebrewSlave || daughter


def participant (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((paragraph7.drop 1).take 4 = ["רבא", "בריה", "דרב", "עולא"]) else
  false

theorem textualCase (h d : Bool) :
    (participant «rava-bar-ulla» = true) ∧
    (((words.drop 16).take 8 = ["עביד", "עבידתא", "כולי", "יומא", "ולאורתא", "זיל", "סחר", "ואכול"] ∧
     (words.drop 39).take 4 = ["לא", "כל", "שכן", "בתו"]) ∧
    (maintained h d = false ↔ h = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (m e s : Nat) :
    (participant «rava-bar-ulla» = true) ∧
    (((words.drop 48).take 4 = ["לא", "נצרכה", "אלא", "להעדפה"]) ∧
    (m ≤ e → s = e - m → m + s = e)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MaintenanceSurplusReading
