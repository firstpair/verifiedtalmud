import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 125a:5–6. The first flag marks an olive-bulk of marrow inside, the second marrow that heals the flesh outside, making the bone a full limb. Either one would make the bone impart impurity in a tent. The mishna exempts the tent, so marrow inside does not heal the outside. Rav Yehuda son of Rabbi Ḥiyya is taken as the catalog’s Yehuda bar Ḥiyya. -/
namespace Talmud.MarrowAndTentImpurity
open Catalog

def paragraph5 : List String := ["ואי", "דאיכא", "כזית", "מוח", "מבפנים", "טומאה", "בוקעת", "ועולה", "באהל", "נמי", "ליטמא", "דליכא", "כזית", "מוח", "בפנים"]
def paragraph6 : List String := ["ואי", "מוח", "מבפנים", "מעלה", "ארוכה", "מבחוץ", "אבר", "מעליא", "היא", "באהל", "נמי", "ליטמא", "אמר", "רב", "יהודה", "בריה", "דרבי", "חייא", "זאת", "אומרת", "מוח", "בפנים", "אינו", "מעלה", "ארוכה", "מבחוץ"]

def words : List String := paragraph5 ++ paragraph6
abbrev tentImpure (oliveMarrow marrowHeals : Bool) : Bool := oliveMarrow || marrowHeals

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 28).take 5 = ["רב", "יהודה", "בריה", "דרבי", "חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((paragraph6.drop 16).take 2 = ["דרבי", "חייא"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rabbi-chiyya» = true) ∧
    ((inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 5).take 3 = ["טומאה", "בוקעת", "ועולה"]) ∧
    (tentImpure true h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (participant «rabbi-chiyya» = true) ∧
    ((inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 35).take 6 = ["מוח", "בפנים", "אינו", "מעלה", "ארוכה", "מבחוץ"]) ∧
    (tentImpure false false = false ∧ tentImpure false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarrowAndTentImpurity
