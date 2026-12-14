import VerifiedTalmud.Catalog
/-! 115b:7. The flags mark a sign above and a sign below the portion. It has both, so it has two markers. With the lower sign missing at most one marker remains, short of the two signs the baraita describes around the words that Moses spoke. -/
namespace Talmud.MarkersAroundTheArkPortion
open Catalog

def words : List String := ["ת\"ר", "(במדבר", "י,", "לה)", "ויהי", "בנסוע", "הארון", "ויאמר", "משה", "פרשה", "זו", "עשה", "לה", "הקב\"ה", "סימניות", "מלמעלה", "ולמטה", "לומר"]

abbrev markerCount (above below : Bool) : Nat := above.toNat + below.toNat

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 2 = ["ויאמר", "משה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 14).take 3 = ["סימניות", "מלמעלה", "ולמטה"]) ∧
    (markerCount a b = 2 ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 7).take 4 = ["ויאמר", "משה", "פרשה", "זו"]) ∧
    (markerCount a false ≤ 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MarkersAroundTheArkPortion
