import VerifiedTalmud.Catalog
/-! 85a:7–8. Take g as the sum one party gave and t as what he takes back, on a holding of h. If they are equal he is left as before. A true flag means the growths came from the blow. The two payments are healing and loss of work; otherwise neither is due. -/
namespace Talmud.HealingGrowthsFromTheBlow
open Catalog

def paragraph7 : List String := ["האי", "ליטול", "ליתן", "מבעי", "ליה", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "ליטול", "זה", "מזה", "מה", "שנתן", "זה:"]
def paragraph8 : List String := ["רפוי", "הכהו", "חייב", "לרפאותו", "וכו':", "[ת\"ר]", "עלו", "בו", "צמחים", "מחמת", "המכה", "ונסתרה", "המכה", "חייב", "לרפאותו", "וחייב", "ליתן", "לו", "דמי", "שבתו", "שלא", "מחמת", "המכה", "אינו", "חייב", "לרפאותו", "ואינו", "חייב", "ליתן", "לו", "דמי", "שבתו"]

def words : List String := paragraph7 ++ paragraph8
abbrev duties (fromBlow : Bool) : Nat := if fromBlow then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 7).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (t g h : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 11).take 5 = ["ליטול", "זה", "מזה", "מה", "שנתן"]) ∧
    (t = g → h + g - t = h) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 23).take 5 = ["עלו", "בו", "צמחים", "מחמת", "המכה"]) ∧
    ((duties b = 2 ↔ b = true) ∧ (duties b = 0 ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HealingGrowthsFromTheBlow
