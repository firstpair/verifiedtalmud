import VerifiedTalmud.Catalog
/-! 8b:1–2. The first flag marks a new knife, the second that it has cut. A new knife carries no residue. The first flag marks that the item was used in worship, the second that it is an accessory of idol worship. Both for Rabbi Yishmael and for Rabbi Akiva, accessories are forbidden only once used in worship. Rabbi Yishmael is the Tanna Rabbi Yishmael ben Elisha. -/
namespace Talmud.NewKnifeAndIdolatrousAccessories
open Catalog

def paragraph1 : List String := ["בחדשה"]
def paragraph2 : List String := ["חדשה", "בין", "לר'", "ישמעאל", "בין", "לר'", "עקיבא", "משמשי", "עבודת", "כוכבים", "הן", "ומשמשי", "עבודת", "כוכבים", "אינן", "אסורין", "עד", "שיעבדו", "איבעית", "אימא", "דפסק", "ביה", "גווזא", "לעבודת", "כוכבים", "ואיבעית", "אימא", "בישנה", "שליבנה", "באור"]

def words : List String := paragraph1 ++ paragraph2
abbrev residue (newKnife cut : Bool) : Bool := cut && !newKnife
abbrev accessoryForbidden (worshipped accessory : Bool) : Bool := accessory && worshipped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["לר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 2 = ["לר'", "עקיבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 1 = ["בחדשה"]) ∧
    (residue true c = false ∧ residue false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 7 = ["ומשמשי", "עבודת", "כוכבים", "אינן", "אסורין", "עד", "שיעבדו"]) ∧
    (accessoryForbidden w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NewKnifeAndIdolatrousAccessories
