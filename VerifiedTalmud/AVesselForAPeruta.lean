import VerifiedTalmud.Catalog
/-! 99b:3–5. Rav Pappa: where goods are measured by vessels, a vessel per peruta. Of a 400-dinar ketuba she sold for a hundred each; to the last she sold land worth a hundred and a dinar for a hundred, so only his sale is void. Rav Sheisha son of Rav Idi explains it with separate small plots. Values in dinars, with the excess dinar added to the third sale. -/
namespace Talmud.AVesselForAPeruta
open Catalog

def paragraph3 : List String := ["אמר", "רב", "פפא", "באתרא", "דכיילי", "בכני", "דאמר", "ליה", "כנא", "כנא", "בפרוטה"]
def paragraph4 : List String := ["ת\"ש", "היתה", "כתובתה", "ארבע", "מאות", "זוז", "מכרה", "לזה", "במנה", "ולזה", "במנה", "ולאחרון", "יפה", "מנה", "ודינר", "במנה", "של", "אחרון", "בטל", "ושל", "כולן", "מכרן", "קיים"]
def paragraph5 : List String := ["כדאמר", "רב", "שישא", "בריה", "דרב", "אידי", "בקטיני", "הכא", "נמי", "בקטיני"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev ketubah : Nat := 400
abbrev sold (a b c : Nat) : Nat := a + b + c
abbrev lastVoid (a b c : Nat) : Bool := sold a b c > ketubah

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 35).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 8).take 3 = ["כנא", "כנא", "בפרוטה"]) ∧
    (sold 100 100 0 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 22).take 8 = ["ולאחרון", "יפה", "מנה", "ודינר", "במנה", "של", "אחרון", "בטל"]) ∧
    (lastVoid 100 100 101 = false ∧ lastVoid 200 100 101 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AVesselForAPeruta
