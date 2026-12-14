import VerifiedTalmud.Catalog
/-! 28b:12–14. The Sages at Yavne permitted the cow he had fed to the dogs, so his ruling was wrong; liability then depends only on whether he was an expert. Todos the physician of the next paragraph is not the catalog’s Todos of Rome and is not modeled. An expert for the court is exempt from paying for an erroneous ruling; the second flag marks that expertise. -/
namespace Talmud.TarfonsCowAndTheExpertJudge
open Catalog

def paragraph12 : List String := ["מתני׳", "ומעשה", "בפרה", "שניטלה", "האם", "שלה", "והאכילה", "רבי", "טרפון", "לכלבים", "ובא", "מעשה", "לפני", "חכמים", "ביבנה", "והתירוה"]
def paragraph13 : List String := ["ואמר", "תודוס", "הרופא", "אין", "פרה", "וחזירה", "יוצאה", "מאלכסנדריא", "של", "מצרים", "שאין", "חותכין", "האם", "שלה", "בשביל", "שלא", "תלד"]
def paragraph14 : List String := ["אמר", "רבי", "טרפון", "הלכה", "חמורך", "טרפון", "אמר", "לו", "ר'", "עקיבא", "ר'", "טרפון", "אתה", "מומחה", "לב\"ד", "וכל", "המומחה", "לב\"ד", "פטור", "מלשלם:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mustPay (ruledWrongly expert : Bool) := ruledWrongly && !expert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 6).take 4 = ["והאכילה", "רבי", "טרפון", "לכלבים"]) else
  if p = «rabbi-akiva» then decide ((words.drop 42).take 1 = ["עקיבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 10 = ["והאכילה", "רבי", "טרפון", "לכלבים", "ובא", "מעשה", "לפני", "חכמים", "ביבנה", "והתירוה"]) ∧
    (mustPay true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 44).take 3 = ["טרפון", "אתה", "מומחה"]) ∧
    (mustPay w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TarfonsCowAndTheExpertJudge
