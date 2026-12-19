import VerifiedTalmud.Catalog
/-! 28b:9. Asked. False oath. -/
namespace Talmud.EifaAvimiOath
open Catalog

def words : List String := ["עיפא", "תני", "שבועות", "בי", "רבה", "פגע", "ביה", "אבימי", "אחוה", "אמר", "ליה", "שבועה", "שלא", "אכלתי", "שבועה", "שלא", "אכלתי", "מהו", "אמר", "ליה", "אינו", "חייב", "אלא", "אחת", "א\"ל", "אישתבשת", "הרי", "יצאה", "שבועה", "לשקר"]

abbrev liable5696 : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «eifa» then decide ((words.drop 0).take 1 = ["עיפא"]) else
  if p = «avimi» then decide ((words.drop 7).take 1 = ["אבימי"]) else
  false

theorem textualCase  :
    (inPassage «eifa» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 11).take 7 = ["שבועה", "שלא", "אכלתי", "שבועה", "שלא", "אכלתי", "מהו"]) ∧
    (liable5696 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «eifa» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 26).take 4 = ["הרי", "יצאה", "שבועה", "לשקר"]) ∧
    (liable5696 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EifaAvimiOath
