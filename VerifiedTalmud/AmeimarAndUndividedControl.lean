import VerifiedTalmud.Catalog
/-! 50a:6. In this reading a single seller must possess both title and enjoyment. If those components are divided exclusively between two spouses, neither qualifies individually. Compare the earlier allowance for joint consent. Identify the baraita’s Rabbi Elazar by the tannaitic convention. Use two dimensions for his day-or-two criterion, ownership and present control. The temporary separation excludes each party. -/
namespace Talmud.AmeimarAndUndividedControl
open Catalog

def words : List String := ["ואיבעית", "אימא", "אמימר", "דאמר", "כר'", "אלעזר"]
def context50ap5 : List String := ["אבל", "היכא", "דזבינו", "תרוייהו", "לעלמא", "א\"נ", "זבנה", "איהי", "לדידיה", "זבינה", "זביני"]
def context50bp2 : List String := ["רבי", "אלעזר", "אומר", "שניהם", "אינן", "בדין", "יום", "או", "יומים", "זה", "לפי", "שאינו", "תחתיו", "וזה", "לפי", "שאינו", "כספו"]


def combined (title benefit : Bool) := title && benefit

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 2).take 1 = ["אמימר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 4).take 2 = ["כר'", "אלעזר"]) else
  false

theorem twoRights (side : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context50ap5.drop 0).take 5 = ["אבל", "היכא", "דזבינו", "תרוייהו", "לעלמא"] ∧
     (words.drop 0).take 3 = ["ואיבעית", "אימא", "אמימר"]) ∧
    (combined side (!side) = false ∧ combined (!side) side = false ∧ combined true true = true) := by
  refine ⟨by decide, ?_⟩
  cases side <;> decide

theorem parallel (owns controls : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context50bp2.drop 3).take 6 = ["שניהם", "אינן", "בדין", "יום", "או", "יומים"] ∧
     (words.drop 3).take 3 = ["דאמר", "כר'", "אלעזר"]) ∧
    ((combined owns controls = true ↔ owns = true ∧ controls = true) ∧ combined true false = combined false true) := by
  refine ⟨by decide, ?_⟩
  cases owns <;> cases controls <;> decide

end Talmud.AmeimarAndUndividedControl
