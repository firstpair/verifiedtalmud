import VerifiedTalmud.Catalog
/-! 15b:11–13. A true flag marks redemption by relatives. Each position sends one kind of redemption to servitude and the other to freedom. The Sages, identified with Rabbi, hold that every redemption leads to freedom. -/
namespace Talmud.RedemptionToFreedom
open Catalog

def paragraph11 : List String := ["רבי", "יוסי", "הגלילי", "סבר", "מסתברא", "גאולת", "אחרים", "לשיעבוד", "דאי", "אמרת", "לשחרור", "הוו", "מימנעי", "ולא", "פרקי", "ליה", "ור\"ע", "סבר", "מסתברא", "גאולת", "קרובים", "לשיעבוד", "דאי", "אמרת", "לשחרור", "כל", "יומא", "ויומא", "אזל", "ומזבין", "נפשיה"]
def paragraph12 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "זו", "דברי", "רבי", "יוסי", "הגלילי", "ור\"ע", "אבל", "חכ\"א", "הכל", "לשחרור"]
def paragraph13 : List String := ["מאן", "חכמים", "רבי", "היא", "דמפיק", "ליה", "להאי", "באלה", "לדרשה", "אחרינא", "ומקרא", "נדרש", "בין", "לפניו", "ובין", "לאחריו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev galileanFree (byRelatives : Bool) := byRelatives
abbrev opposingFree (byRelatives : Bool) := !byRelatives
abbrev sagesFree (_byRelatives : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "הגלילי", "סבר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 32).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 1 = ["יוחנן"]) else
  if p = «rabi» then decide ((words.drop 49).take 2 = ["רבי", "היא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["רבי", "יוסי", "הגלילי", "סבר", "מסתברא", "גאולת", "אחרים", "לשיעבוד"] ∧
     (words.drop 18).take 4 = ["מסתברא", "גאולת", "קרובים", "לשיעבוד"]) ∧
    (galileanFree r = !opposingFree r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 45).take 2 = ["הכל", "לשחרור"] ∧
     (words.drop 47).take 4 = ["מאן", "חכמים", "רבי", "היא"]) ∧
    (sagesFree r = galileanFree r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedemptionToFreedom
