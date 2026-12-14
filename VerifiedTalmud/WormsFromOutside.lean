import VerifiedTalmud.Catalog
/-! 67b:8–10. The first version of the statement of Rav Sheisha son of Rav Idi, whose name the paragraph spells ששת. When they grow from the fish itself. Rav Ashi supports this: had they come from outside they would be found in the gut passage. -/
namespace Talmud.WormsFromOutside
open Catalog

def paragraph8 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "קוקיאני", "אסירי", "מאי", "טעמא", "מעלמא", "אתו"]
def paragraph9 : List String := ["מתקיף", "לה", "רב", "אשי", "אי", "מעלמא", "אתו", "לישתכחו", "דרך", "בית", "הריעי"]
def paragraph10 : List String := ["איכא", "דאמרי", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "קוקיאני", "שרו", "מאי", "טעמא", "מיניה", "גבלי", "אמר", "רב", "אשי", "פשיטא", "דאי", "מעלמא", "קא", "אתו", "לישתכחו", "דרך", "בית", "הריעי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev permittedWorm (fromOutside : Bool) := !fromOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 27).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  if p = «rav-ashi» then decide ((words.drop 14).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["קוקיאני", "אסירי", "מאי", "טעמא", "מעלמא", "אתו"]) ∧
    (permittedWorm true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 6 = ["קוקיאני", "שרו", "מאי", "טעמא", "מיניה", "גבלי"]) ∧
    (permittedWorm o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WormsFromOutside
