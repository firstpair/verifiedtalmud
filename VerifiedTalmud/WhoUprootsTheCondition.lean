import VerifiedTalmud.Catalog
/-! 84b:5–6. The first flag marks a condition contrary to the Torah and the second that the husband uproots the obligation. Rav Adda son of Rav Ika has no catalog entry. She acts only to fulfill his condition, so he is the one who uproots, and the condition would be void. Ravina is read as Ravina I. -/
namespace Talmud.WhoUprootsTheCondition
open Catalog

def paragraph5 : List String := ["אמר", "רב", "אדא", "בריה", "דרב", "איקא", "כי", "אמרינן", "מתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל", "כגון", "שארה", "כסותה", "ועונתה", "דהוא", "קא", "עקר", "אבל", "הכא", "איהי", "קא", "עקרה"]
def paragraph6 : List String := ["מתקיף", "לה", "רבינא", "כלום", "קא", "עקרה", "איהי", "אלא", "לקיומי", "לתנאי", "דידיה", "אישתכח", "דאיהו", "קא", "עקר"]

def words : List String := paragraph5 ++ paragraph6
abbrev conditionVoid (againstTorah husbandUproots : Bool) := againstTorah && husbandUproots

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 29).take 1 = ["רבינא"]) else
  false

theorem textualCase (t h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 8 = ["דהוא", "קא", "עקר", "אבל", "הכא", "איהי", "קא", "עקרה"]) ∧
    (conditionVoid t h = true ↔ t = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 38).take 4 = ["אישתכח", "דאיהו", "קא", "עקר"]) ∧
    (conditionVoid t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhoUprootsTheCondition
