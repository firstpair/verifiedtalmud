import VerifiedTalmud.Catalog
/-! 12a:21. The first flag marks the soft material of the basket. The second marks whether it meets something hard. In Rabbi Shmuel bar Naḥmani’s explanation the outcome depends on the material alone. -/
namespace Talmud.SoftMaterialWithstands
open Catalog

def words : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "דבר", "רך", "שיכול", "לעמוד", "בפני", "דבר", "רך", "ובפני", "דבר", "קשה"]

abbrev withstands (soft _againstHard : Bool) := soft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 5).take 10 = ["דבר", "רך", "שיכול", "לעמוד", "בפני", "דבר", "רך", "ובפני", "דבר", "קשה"]) ∧
    (withstands true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s a b : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 5).take 2 = ["דבר", "רך"]) ∧
    (withstands s a = withstands s b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases b <;> decide

end Talmud.SoftMaterialWithstands
