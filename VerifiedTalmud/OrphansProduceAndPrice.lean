import VerifiedTalmud.Catalog
/-! 52a:21–22. The first flag records that the price fell. The second applies Rav Ḥanilai bar Idi’s rule, on which orphans acquire only by payment. He argues that the rule would harm the orphans, since sellers would then demand payment first. Without the rule there is no withdrawal. -/
namespace Talmud.OrphansProduceAndPrice
open Catalog

def paragraph21 : List String := ["אמשיכו", "להו", "פירי", "ליתמי", "אייקר", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש", "זול", "סבור", "מינה", "היינו", "דרב", "חנילאי", "בר", "אידי"]
def paragraph22 : List String := ["א\"ל", "רב", "שישא", "בריה", "דרב", "אידי", "הא", "רעה", "היא", "לדידהו", "דזמנין", "דמצטרכי", "לפירי", "וליכא", "דיהיב", "להו", "עד", "דיהבי", "זוזי"]

def words : List String := paragraph21 ++ paragraph22
abbrev orphansRetract (priceFell hanilaiRuleApplied : Bool) := priceFell && hanilaiRuleApplied

def inPassage (p : Person) : Bool :=
  if p = «rav-hanilai-b-idi» then decide ((words.drop 16).take 3 = ["חנילאי", "בר", "אידי"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 20).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 11).take 8 = ["זול", "סבור", "מינה", "היינו", "דרב", "חנילאי", "בר", "אידי"]) ∧
    (orphansRetract f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 25).take 4 = ["הא", "רעה", "היא", "לדידהו"] ∧
     (words.drop 32).take 6 = ["וליכא", "דיהיב", "להו", "עד", "דיהבי", "זוזי"]) ∧
    (orphansRetract f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OrphansProduceAndPrice
