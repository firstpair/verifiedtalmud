import VerifiedTalmud.Catalog
/-! 56a:11–12. The flag marks an animal bought after its birth. The objection to the teaching recited before Rav rests on this rule. Rabbi Asi reports in the name of Rabbi Yoḥanan that all ten enter the pen; one in ten is the tithe. -/
namespace Talmud.FetusesBoughtInTheWomb
open Catalog

def paragraph11 : List String := ["תני", "תנא", "קמיה", "דרב", "איזהו", "אתנן", "שנכנס", "לדיר", "להתעשר", "כל", "שנתנו", "לה", "וחזר", "ולקחו", "הימנה", "והא", "איפסיל", "ליה", "בלוקח"]
def paragraph12 : List String := ["אישתמיטתיה", "הא", "דאמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "לקח", "עשרה", "עוברין", "במעי", "אמן", "כולם", "נכנסין", "לדיר", "להתעשר"]

def words : List String := paragraph11 ++ paragraph12
abbrev entersPen (boughtAfterBirth : Bool) := !boughtAfterBirth

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["קמיה", "דרב"]) else
  if p = «rabbi-assi» then decide ((words.drop 22).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["והא", "איפסיל", "ליה", "בלוקח"]) ∧
    (entersPen true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 9 = ["לקח", "עשרה", "עוברין", "במעי", "אמן", "כולם", "נכנסין", "לדיר", "להתעשר"]) ∧
    (n = 10 → n / 10 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FetusesBoughtInTheWomb
