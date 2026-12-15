import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:18–19. He is exempt; the number is the value of the barley conceded. One might think he pays the barley he conceded; Rabba bar Natan teaches he is exempt entirely, so whenever the barley has value his payment falls short of it. -/
namespace Talmud.WheatClaimedBarleyConceded
open Catalog

def paragraph18 : List String := ["גופא", "אמר", "רבה", "בר", "נתן", "טענו", "חטין", "והודה", "לו", "בשעורין", "פטור", "מאי", "קמ\"ל", "תנינא", "טענו", "חטין", "והודה", "לו", "בשעורין", "פטור"]
def paragraph19 : List String := ["אי", "מהתם", "הוה", "אמינא", "פטור", "מדמי", "חטין", "וחייב", "בדמי", "שעורין", "קמ\"ל", "דפטור", "לגמרי"]

def words : List String := paragraph18 ++ paragraph19
abbrev pays (claimedSame : Bool) (concededValue : Nat) : Nat := if claimedSame then concededValue else 0
abbrev naive (v : Nat) : Nat := v

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-natan» then decide ((words.drop 2).take 3 = ["רבה", "בר", "נתן"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabba-b-natan» = true ∧
     (words.drop 5).take 6 = ["טענו", "חטין", "והודה", "לו", "בשעורין", "פטור"]) ∧
    (pays false v = 0) := by
  refine ⟨by decide, ?_⟩
  unfold pays
  simp

theorem consequence (v : Nat) :
    (inPassage «rabba-b-natan» = true ∧
     (words.drop 22).take 8 = ["הוה", "אמינא", "פטור", "מדמי", "חטין", "וחייב", "בדמי", "שעורין"]) ∧
    (v > 0 → pays false v < naive v) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [pays, naive] <;> omega

end Talmud.WheatClaimedBarleyConceded
