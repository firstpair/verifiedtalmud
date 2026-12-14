import VerifiedTalmud.Catalog
/-! 41b:15. The second flag records that the impurity has emerged. Rabbi Shimon applies one condition to both. -/
namespace Talmud.ImpurityOnEmergence
open Catalog

def words : List String := ["פולטת", "ש\"ז", "מנין", "ת\"ל", "יהיה", "ור'", "שמעון", "אומר", "דיה", "כבועלה", "מה", "בועלה", "אינו", "מטמא", "עד", "שתצא", "טומאה", "לחוץ", "אף", "היא", "אינה", "מטמאה", "עד", "שתצא", "טומאתה", "לחוץ"]

abbrev impure (_woman emerged : Bool) := emerged

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 1 = ["שמעון"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 8 = ["מה", "בועלה", "אינו", "מטמא", "עד", "שתצא", "טומאה", "לחוץ"]) ∧
    (impure false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 8 = ["אף", "היא", "אינה", "מטמאה", "עד", "שתצא", "טומאתה", "לחוץ"]) ∧
    (impure w e = impure (!w) e) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.ImpurityOnEmergence
