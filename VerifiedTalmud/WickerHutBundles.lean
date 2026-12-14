import VerifiedTalmud.Catalog
/-! 13b:3–4. Rav Pappa explains Rabbi Abba’s ruling by assuming he undoes them. Rav Huna son of Rav Yehoshua says it is not, even if left tied. -/
namespace Talmud.WickerHutBundles
open Catalog

def paragraph3 : List String := ["א\"ר", "אבא", "הני", "צריפי", "דאורבני", "כיון", "שהותרה", "ראשי", "מעדנים", "שלהן", "כשרין", "והא", "אגידי", "מתתאי", "אמר", "רב", "פפא", "דשרי", "להו"]
def paragraph4 : List String := ["(ואמר)", "רב", "הונא", "בריה", "דרב", "יהושע", "אפילו", "תימא", "דלא", "שרי", "להו", "כל", "אגד", "שאינו", "עשוי", "לטלטלו", "לא", "שמיה", "אגד"]

def words : List String := paragraph3 ++ paragraph4
abbrev bundle (untiedBelow madeToCarry : Bool) := !untiedBelow && madeToCarry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["אבא", "הני"]) else
  if p = «rav-pappa» then decide ((words.drop 15).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 20).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 14).take 5 = ["אמר", "רב", "פפא", "דשרי", "להו"]) ∧
    (bundle true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 30).take 8 = ["כל", "אגד", "שאינו", "עשוי", "לטלטלו", "לא", "שמיה", "אגד"]) ∧
    (bundle u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.WickerHutBundles
