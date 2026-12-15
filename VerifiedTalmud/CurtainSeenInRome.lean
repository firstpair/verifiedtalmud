import VerifiedTalmud.Catalog
/-! 17b:7. I saw the Curtain in the city of Rome. The first flag is that he saw it in Rome; the second that the drops were on the Curtain. Several drops of blood were on it. -/
namespace Talmud.CurtainSeenInRome
open Catalog

def words : List String := ["והיינו", "דאמר", "רבי", "אלעזר", "בר", "רבי", "יוסי", "אני", "ראיתיה", "בעיר", "[רומי]", "והוו", "עליה", "כמה", "טיפי", "דמים"]

abbrev sawDrops (inRome onCurtain : Bool) : Bool := inRome && onCurtain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 2).take 5 = ["רבי", "אלעזר", "בר", "רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 7).take 3 = ["אני", "ראיתיה", "בעיר"]) ∧
    (sawDrops true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 11).take 5 = ["והוו", "עליה", "כמה", "טיפי", "דמים"]) ∧
    (sawDrops r true = r ∧ sawDrops false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CurtainSeenInRome
