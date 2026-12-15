import VerifiedTalmud.Catalog
/-! 139a:2–3. The first flag marks a nest found by chance, the second one already at hand. A prepared nest is excluded. The first flag marks a nest in his domain, the second a declaration of consecration. Like his house, only what is in his domain can be consecrated. -/
namespace Talmud.PreparedNestAndConsecratedNest
open Catalog

def paragraph2 : List String := ["הני", "מוקדשין", "היכי", "דמי", "אילימא", "דהוה", "ליה", "קן", "בתוך", "ביתו", "ואקדשיה", "מי", "מיחייב", "(דברים", "כב,", "ו)", "כי", "יקרא", "קן", "צפור", "פרט", "למזומן"]
def paragraph3 : List String := ["אלא", "דחזא", "קן", "בעלמא", "ואקדשיה", "ומי", "קדוש", "(ויקרא", "כז,", "יד)", "איש", "כי", "יקדיש", "את", "ביתו", "קדש", "אמר", "רחמנא", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]

def words : List String := paragraph2 ++ paragraph3
abbrev mitzvaApplies (foundByChance prepared : Bool) : Bool := foundByChance && !prepared
abbrev consecrates (inHisDomain declares : Bool) : Bool := inHisDomain && declares

theorem textualCase (c : Bool) :
    ((words.drop 20).take 2 = ["פרט", "למזומן"]) ∧
    (mitzvaApplies c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    ((words.drop 40).take 6 = ["מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]) ∧
    (consecrates false d = false ∧ consecrates true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PreparedNestAndConsecratedNest
