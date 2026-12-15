import VerifiedTalmud.Catalog
/-! 27b:2–3. Orla is nullified when the permitted part is two hundred times the forbidden part. Rava contrasts it with consecrated wood, which is not nullified even in a thousand; that part is not modeled. The flags mark that the wood was consecrated and that the kindler misused it. Rava’s reformulation of Rami bar Hama’s difficulty: misuse transfers the wood to non-sacred status. -/
namespace Talmud.OrlaTwoHundredSanctityThousand
open Catalog

def paragraph2 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "תנור", "שהסיקו", "בעצי", "הקדש", "ואפה", "בו", "הפת", "לרבנן", "דשרו", "בקמייתא", "מאי", "א\"ל", "הפת", "אסורה", "ומה", "בין", "זו", "לערלה", "אמר", "רבא", "הכי", "השתא", "ערלה", "בטילה", "במאתים", "הקדש", "אפילו", "באלף", "לא", "בטיל"]
def paragraph3 : List String := ["אלא", "אמר", "רבא", "אי", "קשיא", "ליה", "הא", "קשיא", "והלא", "מעל", "המסיק", "וכל", "היכא", "דמעל", "המסיק", "נפקו", "להו", "לחולין"]

def words : List String := paragraph2 ++ paragraph3
abbrev orlaBatel (forbidden permitted : Nat) : Prop := 200 * forbidden ≤ permitted
abbrev stillSacred (consecrated misused : Bool) : Bool := consecrated && !misused

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 5 = ["בעא", "מיניה", "רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 3 = ["מרב", "חסדא", "תנור"]) else
  if p = «rava» then decide ((words.drop 25).take 3 = ["אמר", "רבא", "הכי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 3 = ["ערלה", "בטילה", "במאתים"]) ∧
    (orlaBatel 1 p ↔ 200 ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold orlaBatel
  omega

theorem consequence (c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 3 = ["והלא", "מעל", "המסיק"]) ∧
    (stillSacred true true = false ∧ stillSacred c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OrlaTwoHundredSanctityThousand
