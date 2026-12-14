import VerifiedTalmud.Catalog
/-! 8b:9–10. Start with one term and add one for each further word. Digon is two, trigon three, tetragon four and pentagon five. -/
namespace Talmud.CountingNaziriteTerms
open Catalog

def paragraph9 : List String := ["ת\"ר", "הריני", "נזיר", "ואחת", "מונה", "שתים", "ועוד", "מונה", "שלש", "ושוב", "מונה", "ארבע", "פשיטא", "מהו", "דתימא", "ושוב", "כי", "כולהו", "והויא", "ליה", "שית", "קמ\"ל", "דלא:"]
def paragraph10 : List String := ["ת\"ר", "הריני", "נזיר", "סומכוס", "אומר", "הן", "אחת", "דיגון", "שתים", "טריגון", "שלש", "טטרגון", "ארבע", "פונטיגון", "חמש:"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 26).take 1 = ["סומכוס"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 3).take 9 = ["ואחת", "מונה", "שתים", "ועוד", "מונה", "שלש", "ושוב", "מונה", "ארבע"]) ∧
    (n = 1 → n + 1 = 2 ∧ n + 2 = 3 ∧ n + 3 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d t q p : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 30).take 7 = ["דיגון", "שתים", "טריגון", "שלש", "טטרגון", "ארבע", "פונטיגון"]) ∧
    (d = 2 → t = 3 → q = 4 → p = 5 → d + t + q + p = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CountingNaziriteTerms
