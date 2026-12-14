import VerifiedTalmud.Catalog
/-! 26a:13–15. The flags mark forgetting the eiruv and carrying into his own house. His house is forbidden. It forbids carrying into or out of his house both for him and for the others. The flags mark the two. Rav Huna son of Rav Yehoshua says in Rav Sheshet’s name that there is no contradiction. -/
namespace Talmud.OneWhoForgotTheEruv
open Catalog

def paragraph13 : List String := ["וכן", "שמעתי", "הימנו", "אנשי", "חצר", "ששכח", "אחד", "ולא", "עירב", "ביתו", "אסור:"]
def paragraph14 : List String := ["והתנן", "ביתו", "אסור", "להוציא", "ולהכניס", "לו", "ולהן"]
def paragraph15 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "רב", "ששת", "לא", "קשיא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev houseForbidden (forgotEiruv intoHisHouse : Bool) := forgotEiruv && intoHisHouse
abbrev forbiddenFor (forHim forThem : Bool) := forHim || forThem

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 19).take 4 = ["רב", "הונא", "בריה", "דרב"]) else
  if p = «rav-sheshet» then decide ((words.drop 24).take 4 = ["אמר", "רב", "ששת", "לא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 5 = ["ששכח", "אחד", "ולא", "עירב", "ביתו"]) ∧
    (houseForbidden f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h t : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 6 = ["ביתו", "אסור", "להוציא", "ולהכניס", "לו", "ולהן"]) ∧
    (forbiddenFor h t = false ↔ h = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.OneWhoForgotTheEruv
