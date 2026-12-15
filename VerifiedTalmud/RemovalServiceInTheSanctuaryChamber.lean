import VerifiedTalmud.Catalog
/-! 24b:4–5. Use the inner classification for the exemption discussed here. The chamber lies outside the veil. Use the additional conjunction to include the chamber while retaining everything already within the veil. -/
namespace Talmud.RemovalServiceInTheSanctuaryChamber
open Catalog

def paragraph4 : List String := ["בעי", "רבא", "עבודת", "סילוק", "בהיכל", "מהו", "לפנים", "מדמינן", "ליה", "או", "לחוץ", "מדמינן", "ליה"]
def paragraph5 : List String := ["הדר", "פשטא", "מבית", "ולמבית"]

def words : List String := paragraph4 ++ paragraph5
abbrev innerRule (withinVeil chamber extended : Bool) := withinVeil || (chamber && extended)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["בעי", "רבא", "עבודת", "סילוק", "בהיכל", "מהו"] ∧
     (words.drop 6).take 7 = ["לפנים", "מדמינן", "ליה", "או", "לחוץ", "מדמינן", "ליה"]) ∧
    (innerRule false true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (v c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["הדר", "פשטא", "מבית", "ולמבית"]) ∧
    (innerRule v c true ≠ innerRule v c false ↔ v = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

end Talmud.RemovalServiceInTheSanctuaryChamber
