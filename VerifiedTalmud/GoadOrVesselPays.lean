import VerifiedTalmud.Catalog
/-! 80a:2–3. The first flag is false for the one who holds the goad. The ruling follows Rav Sheisha son of Rav Idi, except where the ground is known for rocks. The cow has one of the defects named. The second flag records that the seller listed it among defects it does not have. -/
namespace Talmud.GoadOrVesselPays
open Catalog

def paragraph2 : List String := ["גמ׳", "היכא", "דלא", "שני", "בה", "מאן", "משלם", "א\"ר", "פפא", "דנקיט", "פרשא", "משלם", "רב", "שישא", "בריה", "דרב", "אידי", "אמר", "דנקיט", "מנא", "משלם", "והלכתא", "דנקיט", "מנא", "משלם", "ואי", "דוכתא", "דמחזקא", "גונדרי", "תרוייהו", "משלמין"]
def paragraph3 : List String := ["אמר", "רבי", "יוחנן", "המוכר", "פרה", "לחבירו", "ואמר", "לו", "פרה", "זו", "נגחנית", "היא", "נשכנית", "היא", "בעטנית", "היא", "רבצנית", "היא", "והיה", "בה", "מום", "אחד", "וסנפו", "בין", "המומין", "הרי", "זה", "מקח", "טעות", "מום", "זה", "ומום", "אחר", "אין", "זה", "מקח", "טעות"]

def words : List String := paragraph2 ++ paragraph3
abbrev pays (holdsVessel bothLiableLocale : Bool) := holdsVessel || bothLiableLocale
abbrev voidSale (hasNamedDefect listedAmongAbsent : Bool) := hasNamedDefect && listedAmongAbsent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 1 = ["פפא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 13).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 6 = ["ואי", "דוכתא", "דמחזקא", "גונדרי", "תרוייהו", "משלמין"]) ∧
    (pays false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 11 = ["והיה", "בה", "מום", "אחד", "וסנפו", "בין", "המומין", "הרי", "זה", "מקח", "טעות"]) ∧
    (voidSale true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GoadOrVesselPays
