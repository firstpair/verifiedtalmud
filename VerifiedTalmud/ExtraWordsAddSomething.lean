import VerifiedTalmud.Catalog
/-! 138b:3–6. The gift is two hundred zuz and the debt is a positive sum. On the reading Rav Naḥman reports from Huna, the extra words add the gift to the debt. The first flag marks Rabbi Akiva’s view and the second a sale in which the pit was expressly excluded. Rabbi Akiva agrees in that case that no path need be bought. -/
namespace Talmud.ExtraWordsAddSomething
open Catalog

def paragraph3 : List String := ["משום", "דאמר", "כראוי", "לו", "נוטלן", "ונוטל", "את", "חובו", "ודלמא", "כראוי", "לו", "בחובו", "קאמר"]
def paragraph4 : List String := ["אמר", "רב", "נחמן", "אמר", "לי", "הונא", "הא", "מני", "רבי", "עקיבא", "היא", "דדייק", "לישנא", "יתירא"]
def paragraph5 : List String := ["דתנן", "ולא", "את", "הבור", "ולא", "את", "הדות", "אף", "על", "פי", "שכתב", "לו", "עומקא", "ורומא", "וצריך", "ליקח", "לו", "דרך", "דברי", "רבי", "עקיבא"]
def paragraph6 : List String := ["וחכמים", "אומרים", "אין", "צריך", "ליקח", "לו", "דרך", "ומודה", "ר\"ע", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאינו", "צריך", "ליקח", "לו", "דרך"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustBuyPath (akivaView excluded : Bool) := akivaView && !excluded

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 18).take 1 = ["הונא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (debt : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 6 = ["כראוי", "לו", "נוטלן", "ונוטל", "את", "חובו"]) ∧
    (debt > 0 → 200 + debt > 200) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 48).take 7 = ["וחכמים", "אומרים", "אין", "צריך", "ליקח", "לו", "דרך"]) ∧
    (mustBuyPath a true = false ∧ (mustBuyPath a false = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ExtraWordsAddSomething
