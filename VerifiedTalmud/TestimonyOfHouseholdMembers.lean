import VerifiedTalmud.Catalog
/-! 27b:13–14. View 0 is the first baraita, 1 the second. The first flag says the witness is of her household, the second that it is she or her husband. The first excludes her household; the second accepts all but herself and her husband. The Gemara asks whether the views of Rav Pappi and Rav Ashi (and of Rav Pappa) follow this dispute of tanna’im. Under the second baraita only she and her husband are excluded. -/
namespace Talmud.TestimonyOfHouseholdMembers
open Catalog

def paragraph13 : List String := ["לימא", "כתנאי", "זו", "עדות", "איש", "ואשה", "תינוק", "ותינוקת", "אביה", "ואמה", "ואחיה", "ואחותה", "אבל", "לא", "בנה", "ובתה", "לא", "עבדה", "ושפחתה", "ותניא", "אידך", "הכל", "נאמנין", "להעיד", "חוץ", "מהימנה", "ובעלה"]
def paragraph14 : List String := ["דרב", "פפי", "ודרב", "אשי", "תנאי", "היא", "דרב", "פפא", "מי", "לימא", "תנאי", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev trustedWitness (view : Nat) (household selfOrHusband : Bool) : Bool := if view = 0 then !household && !selfOrHusband else !selfOrHusband

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 27).take 2 = ["דרב", "פפי"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 2 = ["ודרב", "אשי"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 7 = ["אבל", "לא", "בנה", "ובתה", "לא", "עבדה", "ושפחתה"]) ∧
    (trustedWitness 0 true false = false ∧ trustedWitness 1 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 27).take 6 = ["דרב", "פפי", "ודרב", "אשי", "תנאי", "היא"]) ∧
    (trustedWitness 1 a b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TestimonyOfHouseholdMembers
