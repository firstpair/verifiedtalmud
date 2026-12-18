import VerifiedTalmud.Catalog
/-! 83a:1. Rabbi begins the first recommendation at 82b:19. Rabbi Yosei speaks of Babylonia. The flags describe one candidate language and exclude simultaneous Greek and Persian identity. Use w for permission to study Greek wisdom. Compare a speech recommendation independent of w with one that would additionally require w. -/
namespace Talmud.ACommonLanguageAcrossTwoRecommendations
open Catalog

def words : List String := ["לשון", "סורסי", "למה", "או", "לשון", "הקדש", "או", "לשון", "יונית", "וא\"ר", "יוסי", "בבל", "לשון", "ארמי", "למה", "או", "לשון", "הקדש", "או", "לשון", "פרסי", "אמרי", "לשון", "יוני", "לחוד", "חכמת", "יונית", "לחוד"]

def context82bp19 : List String := ["וחכמת", "יוונית", "מי", "אסירא", "והתניא", "אמר", "רבי", "בארץ", "ישראל"]
def context83ap1 : List String := ["לשון", "סורסי", "למה", "או", "לשון", "הקדש", "או", "לשון", "יונית", "וא\"ר", "יוסי", "בבל", "לשון", "ארמי", "למה", "או", "לשון", "הקדש", "או", "לשון", "פרסי", "אמרי", "לשון", "יוני", "לחוד", "חכמת", "יונית", "לחוד"]
abbrev advised1989 (east sacred greek persian : Bool) := sacred || (if east then persian else greek)
def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context82bp19.drop 6).take 1 = ["רבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context83ap1.drop 10).take 1 = ["יוסי"]) else
  false

theorem textualCase (s g p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["או", "לשון", "הקדש", "או", "לשון", "יונית"] ∧
     (words.drop 15).take 6 = ["או", "לשון", "הקדש", "או", "לשון", "פרסי"]) ∧
    ((g && p) = false → ((advised1989 false s g p && advised1989 true s g p) = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 7 = ["אמרי", "לשון", "יוני", "לחוד", "חכמת", "יונית", "לחוד"]) ∧
    (advised1989 false false true false ≠ (advised1989 false false true false && w) ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ACommonLanguageAcrossTwoRecommendations
