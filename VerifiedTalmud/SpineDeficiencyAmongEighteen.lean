import VerifiedTalmud.Catalog
/-! 42b:3–4. Beit Shammai say two vertebrae, Beit Hillel one; Rav Yehuda, citing Shmuel, applies the same to a tereifa. The omasum and reticulum are counted as one case, so one is removed and the spine is added; the total stays eighteen. -/
namespace Talmud.SpineDeficiencyAmongEighteen
open Catalog

def paragraph3 : List String := ["והאיכא", "חסרון", "בשדרה", "דתנן", "כמה", "חסרון", "בשדרה", "בש\"א", "שתי", "חוליות", "וב\"ה", "אומרים", "חוליא", "אחת", "ואמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "לטרפה"]
def paragraph4 : List String := ["המסס", "ובית", "הכוסות", "דקא", "חשבת", "להו", "בתרתי", "חשבינהו", "בחדא", "אפיק", "חדא", "ועייל", "חדא"]

def words : List String := paragraph3 ++ paragraph4
abbrev needed (shammai : Bool) : Nat := if shammai then 2 else 1
abbrev afterSwap (total : Nat) : Nat := total - 1 + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 2 = ["שתי", "חוליות"]) ∧
    (needed true + n = 2 + n ∧ needed false + n = 1 + n) := by
  refine ⟨by decide, ?_⟩
  simp [needed] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 4 = ["אפיק", "חדא", "ועייל", "חדא"]) ∧
    (afterSwap 18 = 18 ∧ afterSwap (n + 1) = n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold afterSwap
  omega

end Talmud.SpineDeficiencyAmongEighteen
