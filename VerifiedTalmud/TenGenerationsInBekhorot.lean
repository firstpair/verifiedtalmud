import VerifiedTalmud.Catalog
/-! 17a:1. Rav Huna locates Rabban Shimon ben Gamliel’s phrase in the case that addresses descendants. Numbering from one, the express range covers the tenth and each earlier positive generation. An earlier positive generation lies within the express range whenever a later one does. Nothing here decides the status beyond the ten named generations. -/
namespace Talmud.TenGenerationsInBekhorot
open Catalog

def words : List String := ["היינו", "דאמר", "ליה", "רבן", "שמעון", "בן", "גמליאל", "אפילו", "עד", "עשרה", "דורות", "פטורין", "אלא", "לרב", "הונא", "דאמר", "לא", "נחית", "תנא", "קמא", "לדרי", "מאי", "אפילו", "עד", "עשרה", "דורות", "אמר", "לך", "רב", "הונא", "רבן", "שמעון", "בן", "גמליאל", "אהעמיד", "קאי", "דנחית", "לדרי"]

def covered (g : Nat) := 1 ≤ g ∧ g ≤ 10

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 3).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-huna» then decide ((words.drop 28).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 5 = ["אפילו", "עד", "עשרה", "דורות", "פטורין"] ∧
     (words.drop 34).take 4 = ["אהעמיד", "קאי", "דנחית", "לדרי"]) ∧
    (0 < g → g ≤ 10 → covered g ∧ covered 10) := by
  refine ⟨by decide, ?_⟩
  unfold covered
  omega

theorem consequence (g h : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 4 = ["אפילו", "עד", "עשרה", "דורות"]) ∧
    (0 < g → g ≤ h → covered h → covered g) := by
  refine ⟨by decide, ?_⟩
  unfold covered
  omega

end Talmud.TenGenerationsInBekhorot
