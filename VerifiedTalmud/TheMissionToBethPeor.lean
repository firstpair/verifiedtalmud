import VerifiedTalmud.Catalog
import VerifiedTalmud.OppositeVantage
/-! 13b:27. The object of the Roman mission is supplied in Sotah 14a:1. They ask the garrison of Beth Peor where Moses is buried. Use the two positions of the earlier formalization. In the continuation the party divides. With the two groups on opposite levels, the apparent locations are opposite as well. -/
namespace Talmud.TheMissionToBethPeor
open Catalog

def words : List String := ["וכבר", "שלחה", "מלכות", "הרשעה", "אצל"]

def context14ap1 : List String := ["גסטרא", "של", "בית", "פעור", "הראנו", "היכן", "משה", "קבור", "עמדו", "למעלה", "נדמה", "להם", "למטה", "למטה", "נדמה", "להם", "למעלה", "נחלקו", "לשתי", "כיתות", "אותן", "שעומדים", "למעלה", "נדמה", "להן", "למטה", "למטה", "נדמה", "להן", "למעלה", "לקיים", "מה", "שנאמר", "(דברים", "לד,", "ו)", "ולא", "ידע", "איש", "את", "קבורתו"]
abbrev location1738 := Talmud.OppositeVantage.appears «moses»
def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context14ap1.drop 4).take 4 = ["הראנו", "היכן", "משה", "קבור"]) else
  false

theorem textualCase (s : Prop) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 5 = ["וכבר", "שלחה", "מלכות", "הרשעה", "אצל"]) ∧
    (¬ location1738 s s) := by
  refine ⟨by decide, ?_⟩
  intro x
  exact (Talmud.OppositeVantage.observer s s s s x x).2 Iff.rfl

theorem consequence (g h : Prop) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 5 = ["וכבר", "שלחה", "מלכות", "הרשעה", "אצל"]) ∧
    (location1738 True g → location1738 False h → ¬ (g ↔ h)) := by
  refine ⟨by decide, ?_⟩
  intro x y eq
  exact ((Talmud.OppositeVantage.observer True False g h x y).1.mp eq).mp trivial

end Talmud.TheMissionToBethPeor
