import VerifiedTalmud.Catalog
/-! 16a:7. Way 0 is eating from five limbs (Ḥizkiyya), way 1 from five kinds of cooked dish (Rabbi Yitzḥak Nappaḥa), and way 2 from five flavors (Rabbi Yoḥanan). The fourth view, eating from the shoulder alone, belongs to the speaker written by abbreviation as ר"ל, read as Reish Lakish but not linked. Four amora’im each give one case: five limbs, one shoulder limb, five dishes and five flavors. -/
namespace Talmud.FiveGuiltOfferingsFourWays
open Catalog

def words : List String := ["חזקיה", "אמר", "כגון", "שאכל", "מה'", "אברים", "ר\"ל", "אמר", "אפילו", "תימא", "באבר", "אחד", "משכחת", "לה", "בכתף", "רבי", "יצחק", "נפחא", "אמר", "כגון", "שאכל", "בה'", "מיני", "קדירה", "רבי", "יוחנן", "אמר", "כגון", "שאכל", "בה'", "טעמים:"]

def explainer (way : Nat) : Person := if way = 0 then «hizkiyah-b-hiyya» else if way = 1 then «rabbi-yitzhak-nappaha» else «rabbi-yochanan-b-napacha»
abbrev explanations (limbs shoulder pots tastes : Nat) : Nat := limbs + shoulder + pots + tastes

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 3 = ["חזקיה", "אמר", "כגון"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 15).take 4 = ["רבי", "יצחק", "נפחא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 4 = ["רבי", "יוחנן", "אמר", "כגון"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 9 = ["רבי", "יצחק", "נפחא", "אמר", "כגון", "שאכל", "בה'", "מיני", "קדירה"]) ∧
    (explainer 0 = «hizkiyah-b-hiyya» ∧ explainer 1 = «rabbi-yitzhak-nappaha» ∧ explainer 2 = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c d : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 7 = ["רבי", "יוחנן", "אמר", "כגון", "שאכל", "בה'", "טעמים:"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → explanations a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold explanations
  omega

end Talmud.FiveGuiltOfferingsFourWays
