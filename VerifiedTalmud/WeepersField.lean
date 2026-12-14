import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:13–15. Three: a field where a grave was lost, one where a grave was plowed, and the weepers’ field. The model adds one for each kind. The flags mark bones given up by the mourners and many funerals that passed. Rav Yehoshua bar Abba, citing Ulla, says it is where the dead were handed over; Avimi gives the reason: owners gave up lost limbs there. The catalog entry is written Rabbi Yehoshua bar Abba; the text here has Rav. -/
namespace Talmud.WeepersField
open Catalog

def paragraph13 : List String := ["ושדה", "שנחרש", "בה", "קבר", "בית", "הפרס", "קרי", "ליה", "אין", "והתנן", "שלשה", "בית", "הפרס", "הן", "שדה", "שנאבד", "בה", "קבר", "ושדה", "שנחרש", "בה", "קבר", "ושדה", "בוכין"]
def paragraph14 : List String := ["מאי", "שדה", "בוכין", "רב", "יהושע", "בר", "אבא", "משמיה", "דעולא", "אמר", "שדה", "שמפטירין", "בה", "מתים"]
def paragraph15 : List String := ["וטעמא", "מאי", "אמר", "אבימי", "משום", "יאוש", "בעלים", "נגעו", "בה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev kinds (lostGrave plowedGrave weepers : Nat) : Nat := lostGrave + plowedGrave + weepers
abbrev suspect (abandonedBones manyFunerals : Bool) := abandonedBones && manyFunerals

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-abba» then decide ((words.drop 27).take 4 = ["רב", "יהושע", "בר", "אבא"]) else
  if p = «ulla» then decide ((words.drop 31).take 2 = ["משמיה", "דעולא"]) else
  if p = «avimi» then decide ((words.drop 40).take 2 = ["אמר", "אבימי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehoshua-b-abba» = true ∧
     inPassage «ulla» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 10).take 4 = ["שלשה", "בית", "הפרס", "הן"]) ∧
    (kinds 1 1 1 = 3 ∧ kinds 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold kinds
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehoshua-b-abba» = true ∧
     inPassage «ulla» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 42).take 5 = ["משום", "יאוש", "בעלים", "נגעו", "בה"]) ∧
    (suspect true true = true ∧ suspect a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WeepersField
