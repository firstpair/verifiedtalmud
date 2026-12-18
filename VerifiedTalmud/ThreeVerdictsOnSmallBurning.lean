import VerifiedTalmud.Catalog
/-! 16b:28–29. The flags say whether eating in small amounts counts as eating, and burning in small amounts as burning. Neither way makes it unfit, and burning alone makes it fit. -/
namespace Talmud.ThreeVerdictsOnSmallBurning
open Catalog

def paragraph28 : List String := ["אלא", "מ\"ד", "פיגול", "דברי", "הכל", "מאן", "דאמר", "פסול", "דברי", "הכל", "מאן", "דאמר", "כשר", "דברי", "הכל"]
def paragraph29 : List String := ["מאן", "דאמר", "פיגול", "דברי", "הכל", "קסבר", "דרך", "אכילה", "בכך", "ודרך", "הקטרה", "בכך", "ומ\"ד", "פסול", "דברי", "הכל", "קסבר", "(אין)", "דרך", "אכילה", "בכך", "ואין", "דרך", "הקטרה", "בכך", "והואי", "לה", "כמנחה", "שלא", "הוקטרה", "ומאן", "דאמר", "כשר", "דברי", "הכל", "קסבר", "דרך", "הקטרה", "בכך", "ואין", "דרך", "אכילה", "בכך:"]

def words : List String := paragraph28 ++ paragraph29
abbrev verdict2219 (eatingWay burningWay : Bool) : String := if eatingWay && burningWay then "piggul" else if burningWay then "fit" else "unfit"

theorem textualCase  :
    ((words.drop 20).take 7 = ["קסבר", "דרך", "אכילה", "בכך", "ודרך", "הקטרה", "בכך"]) ∧
    (verdict2219 true true = "piggul") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 13 = ["ומאן", "דאמר", "כשר", "דברי", "הכל", "קסבר", "דרך", "הקטרה", "בכך", "ואין", "דרך", "אכילה", "בכך:"]) ∧
    (verdict2219 false true = "fit" ∧ verdict2219 false false = "unfit") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVerdictsOnSmallBurning
