import VerifiedTalmud.Catalog
/-! 11b:7. Rav Huna rules that the other residents may stop him; flags: the structure lengthens their way, the others consent. The structure lengthens their way around it; without their consent he may not build, and a structure that lengthens nothing would not be stopped on this ground. -/
namespace Talmud.ResidentEnclosingBeforeHisEntrance
open Catalog

def words : List String := ["אמר", "רב", "הונא", "אחד", "מבני", "מבוי", "שבקש", "לסתום", "כנגד", "פתחו", "בני", "מבוי", "מעכבין", "עליו", "שמרבה", "עליהן", "את", "הדרך"]

abbrev mayEnclose (lengthensPath othersConsent : Bool) : Bool := !lengthensPath || othersConsent

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 11 = ["אחד", "מבני", "מבוי", "שבקש", "לסתום", "כנגד", "פתחו", "בני", "מבוי", "מעכבין", "עליו"]) ∧
    (mayEnclose true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 4 = ["שמרבה", "עליהן", "את", "הדרך"]) ∧
    (mayEnclose true false = false ∧ mayEnclose false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidentEnclosingBeforeHisEntrance
