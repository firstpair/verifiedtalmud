import VerifiedTalmud.Catalog
/-! 61b:4–5. Rav Aḥa bar Ya’akov says only one who has inheritance is susceptible to corpse impurity, so a gentile is excluded. The flags mark his view, inheritance and the capacity for purification. The verse gives inheritance to Israel; on Rav Aḥa’s view one without inheritance is not susceptible, whatever his capacity for purification. -/
namespace Talmud.InheritanceAndImpurity
open Catalog

def paragraph4 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "שאני", "הכא", "דא\"ק", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם"]
def paragraph5 : List String := ["כל", "שיש", "לו", "נחלה", "יש", "לו", "טומאה", "וכל", "שאין", "לו", "נחלה", "אין", "לו", "טומאה", "אי", "הכי", "עבדים", "נמי", "לא"]

def words : List String := paragraph4 ++ paragraph5
abbrev susceptible (ahaView inherits purifiable : Bool) : Bool := if ahaView then inherits else purifiable

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בר", "יעקב", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 15).take 7 = ["כל", "שיש", "לו", "נחלה", "יש", "לו", "טומאה"]) ∧
    (susceptible true true false = true ∧ susceptible true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 11).take 4 = ["והתנחלתם", "אותם", "לבניכם", "אחריכם"]) ∧
    (susceptible true false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.InheritanceAndImpurity
