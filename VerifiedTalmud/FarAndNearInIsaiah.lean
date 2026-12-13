import VerifiedTalmud.Catalog
/-! 99a:13. In the reading discussed against Rabbi Yoḥanan’s account, the two histories distinguished by Rabbi Abbahu jointly describe exactly those who are now near. Under Rabbi Abbahu’s identification of the first term with the penitent, only a change from distance to nearness qualifies for the first term rather than the second. -/
namespace Talmud.FarAndNearInIsaiah
open Catalog

def words : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "הנביאים", "לא", "נתנבאו", "אלא", "לבעלי", "תשובה", "אבל", "צדיקים", "גמורים", "עין", "לא", "ראתה", "אלהים", "זולתך", "ופליגא", "דרבי", "אבהו", "דא\"ר", "אבהו", "(א\"ר)", "מקום", "שבעלי", "תשובה", "עומדין", "שם", "צדיקים", "אינן", "עומדין", "שם", "שנאמר", "(ישעיהו", "נז,", "יט)", "שלום", "שלום", "לרחוק", "ולקרוב", "ברישא", "רחוק", "והדר", "קרוב", "מאי", "רחוק", "רחוק", "דמעיקרא", "ומאי", "קרוב", "קרוב", "דמעיקרא", "ודהשתא"]

def formerlyFar (wasNear nowNear : Bool) := !wasNear && nowNear
def alwaysNear (wasNear nowNear : Bool) := wasNear && nowNear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["יוחנן", "כל", "הנביאים"]) else
  if p = «rabbi-abahu» then decide ((words.drop 26).take 2 = ["אבהו", "(א\"ר)"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (w n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 49).take 9 = ["מאי", "רחוק", "רחוק", "דמעיקרא", "ומאי", "קרוב", "קרוב", "דמעיקרא", "ודהשתא"]) ∧
    ((formerlyFar w n || alwaysNear w n) = n) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

theorem consequence (w n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 41).take 8 = ["שלום", "שלום", "לרחוק", "ולקרוב", "ברישא", "רחוק", "והדר", "קרוב"]) ∧
    ((formerlyFar w n = true ∧ alwaysNear w n = false) ↔ w = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

end Talmud.FarAndNearInIsaiah
