import VerifiedTalmud.Catalog
/-! 52a:9–10. The first flag says the person owns it, the second that it is in his possession. The robber has it without owning it, the owner owns it without having it, so neither can. The first flag says the item was stolen from the woman herself, the second that the owner had despaired. Betrothal with her own sela takes effect, which leaves Rav’s rule on other people’s stolen property intact. -/
namespace Talmud.NeitherRobberNorOwnerConsecrates
open Catalog

def paragraph9 : List String := ["כי", "סליק", "ר'", "זירא", "אמרה", "להא", "שמעתא", "קמיה", "דר'", "יוחנן", "אמר", "ליה", "מי", "אמר", "רב", "הכי", "והוא", "לא", "אמר", "והאמר", "ר'", "יוחנן", "גזל", "ולא", "נתייאשו", "הבעלים", "שניהם", "אינם", "יכולים", "להקדיש", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו", "הכי", "קא\"ל", "מי", "אמר", "רב", "כוותי"]
def paragraph10 : List String := ["מיתיבי", "קידשה", "בגזל", "בחמס", "ובגניבה", "או", "שחטף", "סלע", "מידה", "וקדשה", "מקודשת", "התם", "בגזל", "דידה"]

def words : List String := paragraph9 ++ paragraph10
abbrev canConsecrate (isOwner inPossession : Bool) : Bool := isOwner && inPossession
abbrev betrothalTakes (stolenFromHer ownerDespaired : Bool) : Bool := stolenFromHer || ownerDespaired

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["סליק", "ר'", "זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["דר'", "יוחנן"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["מי", "אמר", "רב"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 4 = ["שניהם", "אינם", "יכולים", "להקדיש"]) ∧
    (canConsecrate true false = false ∧ canConsecrate false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 55).take 3 = ["התם", "בגזל", "דידה"]) ∧
    (betrothalTakes true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NeitherRobberNorOwnerConsecrates
